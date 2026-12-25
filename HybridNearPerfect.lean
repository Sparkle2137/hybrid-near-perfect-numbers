import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Hybrid near-perfect numbers of the form 2^k * p^m

`n` is *hybrid* if `σ(n) = 2n + d₁ - d₂` for two distinct divisors `d₁, d₂` of `n`
(question left open in arXiv:2508.06651, Section 6.4).

* `caseA`: if `p` is an odd prime, `k ≥ 1`, `m ≥ 2` and `p > 2^(k+1)`,
  then `2^k * p^m` is not hybrid.
* `caseB`: if `p` is a prime with `p + 1 = 2^(k+1)` (a Mersenne prime), `k ≥ 1`, `m ≥ 2`,
  then `2^k * p^m` is hybrid iff `m = 2` or `(p, k, m) = (3, 1, 3)` (that is `n = 54`).
-/

open ArithmeticFunction Finset

/-- `n` is hybrid near-perfect: `σ(n) = 2n + d₁ - d₂` for distinct divisors `d₁, d₂` of `n`. -/
def IsHybrid (n : ℕ) : Prop :=
  ∃ d₁ d₂ : ℕ, d₁ ∣ n ∧ d₂ ∣ n ∧ d₁ ≠ d₂ ∧
    ((σ 1 n : ℕ) : ℤ) = 2 * (n : ℤ) + d₁ - d₂

lemma sigma_formula {p k m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ((σ 1 (2 ^ k * p ^ m) : ℕ) : ℤ) * ((p : ℤ) - 1)
      = ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ (m + 1) - 1) := by
  have hcop : Nat.Coprime (2 ^ k) (p ^ m) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hodd)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow hp]
  push_cast
  have h2 := geom_sum_mul (2 : ℤ) (k + 1)
  have hq := geom_sum_mul (p : ℤ) (m + 1)
  norm_num at h2
  rw [h2, mul_assoc, hq]

lemma dvd_form {p k m d : ℕ} (hp : p.Prime) (h : d ∣ 2 ^ k * p ^ m) :
    ∃ a ≤ k, ∃ i ≤ m, d = 2 ^ a * p ^ i := by
  obtain ⟨y, z, hy, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hz
  exact ⟨a, ha, i, hi, rfl⟩

/-- The σ-equation is equivalent to `(p-1)(d₂-d₁) = p^m (p - 2^(k+1)) + 2^(k+1) - 1`. -/
lemma key_iff {p k m d₁ d₂ : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ((σ 1 (2 ^ k * p ^ m) : ℕ) : ℤ) = 2 * ((2 ^ k * p ^ m : ℕ) : ℤ) + d₁ - d₂ ↔
      ((p : ℤ) - 1) * ((d₂ : ℤ) - d₁)
        = (p : ℤ) ^ m * ((p : ℤ) - 2 ^ (k + 1)) + 2 ^ (k + 1) - 1 := by
  have hs := sigma_formula (k := k) (m := m) hp hodd
  have hp1 : (p : ℤ) - 1 ≠ 0 := by
    have := hp.two_le; omega
  push_cast
  constructor
  · intro h
    rw [h] at hs
    linear_combination (-1 : ℤ) * hs
  · intro h
    apply mul_right_cancel₀ hp1
    linear_combination hs + h

section
variable {p : ℤ}

lemma not_dvd_of_pos_lt {x : ℤ} (hp : 0 < p) (h0 : 0 < x) (h1 : x < p) : ¬ p ∣ x := by
  intro h
  have := Int.le_of_dvd h0 h
  omega

end

set_option maxHeartbeats 4000000 in
theorem caseA {p k m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hpM : 2 ^ (k + 1) < p) : ¬ IsHybrid (2 ^ k * p ^ m) := by
  rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  -- basic facts in ℤ
  have hM : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpM' : (2 : ℤ) ^ (k + 1) < p := by exact_mod_cast hpM
  have h2a : (2 : ℤ) ^ a ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) ha
  have h2b : (2 : ℤ) ^ b ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hb
  have h1a : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have h1b : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have h2k : (2 : ℤ) ≤ 2 ^ k := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpm : (p : ℤ) ^ 2 ≤ p ^ m := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hm
  have hm0 : m ≠ 0 := by omega
  have hdpm : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self _ hm0
  rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- both divisors are powers of two: sizes
    simp only [pow_zero, mul_one] at E
    have hpi : (1 : ℤ) ≤ (p : ℤ) - 2 ^ (k + 1) := by linarith
    have h3 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ m * ((p : ℤ) - 2 ^ (k + 1)) := by nlinarith
    have hx : (2 : ℤ) ^ b - 2 ^ a ≤ 2 ^ k - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℤ) ≤ (p : ℤ) - 1)
    have h4 : ((p : ℤ) - 1) * (2 ^ k - 1) < (p : ℤ) * p := by nlinarith
    nlinarith
  · -- d₁ = 2^a, d₂ = 2^b p^j : p ∣ 2^(k+1) - 1 - 2^a
    simp only [pow_zero, mul_one] at E
    have hdv : (p : ℤ) ∣ 2 ^ (k + 1) - 1 - 2 ^ a := by
      have hx : (2 : ℤ) ^ (k + 1) - 1 - 2 ^ a
          = ((p : ℤ) - 1) * 2 ^ b * p ^ j - p * 2 ^ a - p ^ m * ((p : ℤ) - 2 ^ (k + 1)) := by
        linear_combination (-1 : ℤ) * E
      rw [hx]
      apply dvd_sub (dvd_sub _ (dvd_mul_right _ _)) (dvd_mul_of_dvd_left hdpm _)
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    exact not_dvd_of_pos_lt hp0 (by linarith) (by linarith) hdv
  · -- d₁ = 2^a p^i ≥ p > d₂ = 2^b, but the right side is positive
    simp only [pow_zero, mul_one] at E
    have hpi : (p : ℤ) ≤ p ^ i := by
      calc (p : ℤ) = p ^ 1 := by ring
        _ ≤ p ^ i := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hi0
    have hd1 : (p : ℤ) ≤ 2 ^ a * p ^ i := by nlinarith
    have hpos : (0 : ℤ) < (p : ℤ) ^ m * ((p : ℤ) - 2 ^ (k + 1)) := by
      apply mul_pos (by positivity) (by linarith)
    have hneg : (2 : ℤ) ^ b - 2 ^ a * p ^ i < 0 := by linarith
    have := mul_neg_of_pos_of_neg (by linarith : (0 : ℤ) < (p : ℤ) - 1) hneg
    linarith
  · -- both divisible by p: p ∣ 2^(k+1) - 1
    have hdv : (p : ℤ) ∣ 2 ^ (k + 1) - 1 := by
      have hx : (2 : ℤ) ^ (k + 1) - 1
          = ((p : ℤ) - 1) * (2 ^ b * p ^ j - 2 ^ a * p ^ i) - p ^ m * ((p : ℤ) - 2 ^ (k + 1)) := by
        linear_combination (-1 : ℤ) * E
      have hdi : (p : ℤ) ∣ (p : ℤ) ^ i := dvd_pow_self _ (by omega)
      have hdj : (p : ℤ) ∣ (p : ℤ) ^ j := dvd_pow_self _ (by omega)
      have h3 : (p : ℤ) ∣ 2 ^ b * p ^ j - 2 ^ a * p ^ i :=
        dvd_sub (Dvd.dvd.mul_left hdj _) (Dvd.dvd.mul_left hdi _)
      rw [hx]
      exact dvd_sub (Dvd.dvd.mul_left h3 _) (Dvd.dvd.mul_right hdpm _)
    exact not_dvd_of_pos_lt hp0 (by linarith) (by linarith) hdv


/-- The last step of the Mersenne case, for `p = 3`, `k = 1`. -/
lemma final_step {a i u : ℕ} (ha : a ≤ 1)
    (E : (2 : ℤ) * (2 ^ a * 3 ^ (i + 1) - 2) = 3 ^ (u + 2) - 1) : a = 1 ∧ i = 0 ∧ u = 0 := by
  have h2 : (3 : ℤ) ^ (u + 2) = 9 * 3 ^ u := by ring
  have hY : (1 : ℤ) ≤ 3 ^ u := one_le_pow₀ (by norm_num)
  rw [h2] at E
  rcases i with _ | i
  · interval_cases a
    · simp only [pow_zero, zero_add, pow_one, one_mul] at E
      linarith
    · simp only [pow_one, zero_add] at E
      rcases u with _ | u
      · exact ⟨rfl, rfl, rfl⟩
      · have h3 : (3 : ℤ) ^ (u + 1) = 3 * 3 ^ u := by ring
        have hZ : (1 : ℤ) ≤ 3 ^ u := one_le_pow₀ (by norm_num)
        rw [h3] at E
        linarith
  · have h1 : (3 : ℤ) ^ (i + 1 + 1) = 9 * 3 ^ i := by ring
    rw [h1] at E
    generalize (3 : ℤ) ^ i = X at E
    generalize (3 : ℤ) ^ u = Y at E hY
    interval_cases a
    · simp only [pow_zero, one_mul] at E; omega
    · simp only [pow_one] at E; omega

set_option maxHeartbeats 4000000 in
theorem caseB {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hpM : p + 1 = 2 ^ (k + 1)) :
    IsHybrid (2 ^ k * p ^ m) ↔ m = 2 ∨ (p = 3 ∧ k = 1 ∧ m = 3) := by
  have hodd : p ≠ 2 := by
    rintro rfl
    have h4 : (4 : ℕ) ∣ 2 ^ (k + 1) := by
      rw [show k + 1 = 2 + (k - 1) by omega, pow_add]; exact dvd_mul_right _ _
    omega
  have hMz : (2 : ℤ) ^ (k + 1) = p + 1 := by exact_mod_cast hpM.symm
  constructor
  · rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
    have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
    rw [hMz] at E
    obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
    obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
    push_cast at E
    have E' : ((p : ℤ) - 1) * (2 ^ a * p ^ i - 2 ^ b * p ^ j) = p ^ m - p := by
      linear_combination (-1 : ℤ) * E
    rcases (by omega : m = 2 ∨ 3 ≤ m) with h | hm3
    · exact Or.inl h
    right
    have hk2 : (2 : ℤ) * 2 ^ k = p + 1 := by rw [← hMz]; ring
    have h2a : (2 : ℤ) ^ a ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) ha
    have h2b : (2 : ℤ) ^ b ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hb
    have h1a : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h1b : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have hp3 : (3 : ℤ) ≤ p := by
      have := hp.two_le; have : (3 : ℕ) ≤ p := by omega
      exact_mod_cast this
    have hp0 : (0 : ℤ) < p := by linarith
    have hp1 : (1 : ℤ) ≤ p := by linarith
    have hpm3 : (p : ℤ) ^ 3 ≤ p ^ m := pow_le_pow_right₀ hp1 hm3
    have hdp : ∀ t : ℕ, t ≠ 0 → (p : ℤ) ∣ (p : ℤ) ^ t := fun t ht => dvd_pow_self _ ht
    have hpp : ∀ t : ℕ, (p : ℤ) ≤ (p : ℤ) ^ (t + 1) := fun t => by
      calc (p : ℤ) = p ^ 1 := by ring
        _ ≤ p ^ (t + 1) := pow_le_pow_right₀ hp1 (by omega)
    have hpp2 : ∀ t : ℕ, (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (t + 2) := fun t =>
      pow_le_pow_right₀ hp1 (by omega)
    -- when d₁ is a pure power of two: p ∣ 2^a
    have caseI0 : i = 0 → j ≠ 0 → False := by
      rintro rfl hj0
      simp only [pow_zero, mul_one] at E'
      have hdv : (p : ℤ) ∣ 2 ^ a := by
        have hx : (2 : ℤ) ^ a = p * 2 ^ a - ((p : ℤ) - 1) * 2 ^ b * p ^ j - p ^ m + p := by
          linear_combination (-1 : ℤ) * E'
        rw [hx]
        apply dvd_add _ (dvd_refl _)
        apply dvd_sub (dvd_sub (dvd_mul_right _ _) _) (hdp m (by omega))
        exact dvd_mul_of_dvd_right (hdp j hj0) _
      exact not_dvd_of_pos_lt hp0 (by linarith) (by linarith) hdv
    have caseJ0 : i ≠ 0 → j = 0 → False := by
      rintro hi0 rfl
      simp only [pow_zero, mul_one] at E'
      have hdv : (p : ℤ) ∣ 2 ^ b := by
        have hx : (2 : ℤ) ^ b = p ^ m - p - ((p : ℤ) - 1) * 2 ^ a * p ^ i + p * 2 ^ b := by
          linear_combination E'
        rw [hx]
        apply dvd_add _ (dvd_mul_right _ _)
        apply dvd_sub (dvd_sub (hdp m (by omega)) (dvd_refl _))
        exact dvd_mul_of_dvd_right (hdp i hi0) _
      exact not_dvd_of_pos_lt hp0 (by linarith) (by linarith) hdv
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · -- i = j = 0 : sizes
      simp only [pow_zero, mul_one] at E'
      have hx : (2 : ℤ) ^ a - 2 ^ b ≤ p - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℤ) ≤ (p : ℤ) - 1)
      have hc : ((p : ℤ) - 1) * ((p : ℤ) - 1) < (p : ℤ) ^ 3 - p := by nlinarith
      linarith
    · exact (caseI0 rfl (by omega)).elim
    · exact (caseI0 rfl (by omega)).elim
    · exact (caseJ0 (by omega) rfl).elim
    · -- i = j = 1 : sizes
      simp only [zero_add, pow_one] at E'
      have hx : (2 : ℤ) ^ a - 2 ^ b ≤ p - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hx
        (mul_nonneg (by linarith) (by linarith) : (0 : ℤ) ≤ ((p : ℤ) - 1) * p)
      have hr : ((p : ℤ) - 1) * (2 ^ a * p - 2 ^ b * p) = (((p : ℤ) - 1) * p) * (2 ^ a - 2 ^ b) := by
        ring
      have hc : (((p : ℤ) - 1) * p) * ((p : ℤ) - 1) < (p : ℤ) ^ 3 - p := by nlinarith
      linarith
    · -- i = 1, j ≥ 2 : d₁ < d₂ but the right side is positive
      simp only [zero_add, pow_one] at E'
      rw [show j + 1 + 1 = j + 2 by omega] at E'
      have hd2 : (p : ℤ) ^ 2 ≤ 2 ^ b * p ^ (j + 2) :=
        calc (p : ℤ) ^ 2 ≤ p ^ (j + 2) := hpp2 j
          _ = 1 * p ^ (j + 2) := by ring
          _ ≤ 2 ^ b * p ^ (j + 2) := mul_le_mul_of_nonneg_right h1b (by positivity)
      have hd1 : (2 : ℤ) ^ a * p < p ^ 2 := by
        have := mul_lt_mul_of_pos_right (by linarith : (2 : ℤ) ^ a < p) hp0
        nlinarith
      have hneg := mul_neg_of_pos_of_neg (by linarith : (0 : ℤ) < (p : ℤ) - 1)
        (by linarith : (2 : ℤ) ^ a * p - 2 ^ b * p ^ (j + 2) < 0)
      have h27 : (27 : ℤ) ≤ (p : ℤ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) hp3 3
        norm_num at this; linarith
      have hc : (p : ℤ) < (p : ℤ) ^ 3 := by nlinarith
      linarith
    · exact (caseJ0 (by omega) rfl).elim
    · -- main case: i ≥ 2, j = 1
      simp only [zero_add, pow_one] at E'
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      have E2 : ((p : ℤ) - 1) * (2 ^ a * p ^ (i + 1) - 2 ^ b) = p ^ s - 1 := by
        apply mul_left_cancel₀ (ne_of_gt hp0)
        linear_combination E'
      have hdv : (p : ℤ) ∣ 2 ^ b + 1 := by
        have hx : (2 : ℤ) ^ b + 1 = p ^ s - ((p : ℤ) - 1) * 2 ^ a * p ^ (i + 1) + p * 2 ^ b := by
          linear_combination E2
        rw [hx]
        apply dvd_add _ (dvd_mul_right _ _)
        apply dvd_sub (hdp s (by omega))
        exact dvd_mul_of_dvd_right (hdp (i + 1) (by omega)) _
      have hle : (p : ℤ) ≤ 2 ^ b + 1 := Int.le_of_dvd (by linarith) hdv
      have hp3' : (p : ℤ) = 3 := by linarith
      have hp3n : p = 3 := by exact_mod_cast hp3'
      subst hp3n
      have hk1 : k = 1 := by
        have : 2 ^ (k + 1) = 2 ^ 2 := by omega
        have := Nat.pow_right_injective (le_refl 2) this
        omega
      subst hk1
      have hb1 : b = 1 := by
        interval_cases b
        · norm_num at hle
        · rfl
      subst hb1
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
      have E3 : (2 : ℤ) * (2 ^ a * 3 ^ (i + 1) - 2) = 3 ^ (u + 2) - 1 := by
        have := E2; push_cast at this; linarith
      obtain ⟨-, -, rfl⟩ := final_step ha E3
      exact ⟨rfl, rfl, rfl⟩
    · -- i ≥ 2, j ≥ 2 : p² ∣ p
      have hdv : (p : ℤ) ^ 2 ∣ p := by
        have hx : (p : ℤ) = p ^ m - ((p : ℤ) - 1) * (2 ^ a * p ^ (i + 2) - 2 ^ b * p ^ (j + 2)) := by
          linear_combination E'
        have hA : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (i + 2) := pow_dvd_pow (p : ℤ) (by omega)
        have hB : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (j + 2) := pow_dvd_pow (p : ℤ) (by omega)
        have hC : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ m := pow_dvd_pow (p : ℤ) (by omega)
        have hD := dvd_sub hC (Dvd.dvd.mul_left
          (dvd_sub (Dvd.dvd.mul_left hA (2 ^ a)) (Dvd.dvd.mul_left hB (2 ^ b))) ((p : ℤ) - 1))
        rwa [← hx] at hD
      have := Int.le_of_dvd hp0 hdv
      nlinarith
  · rintro (rfl | ⟨rfl, rfl, rfl⟩)
    · refine ⟨2 * p, p, ?_, ?_, ?_, ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ⟨2 ^ k' * p, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow_self p two_ne_zero) _
      · have := hp.pos; omega
      · rw [key_iff hp hodd, hMz]; push_cast; ring
    · refine ⟨18, 6, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [key_iff hp hodd]; norm_num


/-! ## The case `m = 2` with `p + 3 ≤ 2^(k+1)` -/

/-- Integer core of the `m = 2` small-`p` case. `A = 2^a`, `B = 2^b`, `N = 2^(k+1)`. -/
lemma m2_core (p N A B : ℤ) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2)
    (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hpN : p + 3 ≤ N) (hN : N % 4 = 0)
    (hA1 : 1 ≤ A) (hA2 : 2 * A ≤ N) (hB1 : 1 ≤ B) (hB2 : 2 * B ≤ N)
    (hAc : A = 1 ∨ A = 2 ∨ A % 4 = 0) (hBc : B = 1 ∨ B = 2 ∨ B % 4 = 0)
    (hpdiv : ¬ p ∣ N * (p + 1))
    (hWodd : ∀ W : ℤ, W % 2 = 1 → W ∣ A → W = 1 ∨ W = -1)
    (F : A * p ^ i - B * p ^ j = N * (p + 1) - p ^ 2 - p - 1) : False := by
  have hp0 : (0 : ℤ) ≤ p + 1 := by linarith
  have hpos : 0 < N * (p + 1) - p ^ 2 - p - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hpN hp0]
  have hbig : N < 2 * (N * (p + 1) - p ^ 2 - p - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℤ) ≤ N - p)
      (by linarith : (0 : ℤ) ≤ p)]
  obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
  obtain ⟨N', hN'⟩ : ∃ N', N = 4 * N' := ⟨N / 4, by omega⟩
  -- parity contradiction when both A and B are even
  have parEE : ∀ (A' B' : ℤ), A = 2 * A' → B = 2 * B' → False := by
    intro A' B' hA hB
    rw [hA, hB, hr, hN'] at F
    interval_cases i <;> interval_cases j <;> ring_nf at F <;> omega
  interval_cases i <;> interval_cases j <;> try simp only [pow_zero, pow_one, mul_one] at F
  · -- (0,0)
    linarith
  · -- (0,1)
    have : 0 < B * p := by nlinarith
    linarith
  · -- (0,2)
    have : 0 < B * p ^ 2 := by positivity
    linarith
  · -- (1,0)
    have key : (p + 1) * (A + p - N) = A + B - 1 := by linear_combination F
    rcases (by omega : A + p - N ≤ 0 ∨ A + p - N = 1 ∨ 2 ≤ A + p - N) with h | h | h
    · have := mul_nonpos_of_nonneg_of_nonpos hp0 h; linarith
    · rw [h] at key
      rcases hAc with hA | hA | hA <;> rcases hBc with hB | hB | hB <;> omega
    · have := mul_le_mul_of_nonneg_left h hp0; linarith
  · -- (1,1)
    have key : (p + 1) * (A - B + p - N) = A - B - 1 := by linear_combination F
    have hZ : 1 ≤ A - B := by
      by_contra hc; push_neg at hc
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ p)
        (by linarith : A - B ≤ 0)
      nlinarith
    rcases (by omega : A - B + p - N ≤ -1 ∨ A - B + p - N = 0 ∨ 1 ≤ A - B + p - N) with h | h | h
    · have := mul_le_mul_of_nonneg_left h hp0; linarith
    · rw [h] at key; linarith
    · have := mul_le_mul_of_nonneg_left h hp0; linarith
  · -- (1,2)
    have key : (p + 1) * (A - B * p + p - N) = A - B * p - 1 := by linear_combination F
    have hZ : 1 ≤ A - B * p := by
      by_contra hc; push_neg at hc
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ p)
        (by linarith : A - B * p ≤ 0)
      nlinarith
    have hBp : p ≤ B * p := by nlinarith
    rcases (by omega : A - B * p + p - N ≤ -1 ∨ A - B * p + p - N = 0 ∨
        1 ≤ A - B * p + p - N) with h | h | h
    · have := mul_le_mul_of_nonneg_left h hp0; linarith
    · rw [h] at key; linarith
    · have := mul_le_mul_of_nonneg_left h hp0; linarith
  · -- (2,0)
    rcases hBc with hB | hB | hB
    · subst hB
      exact hpdiv ⟨A * p + p + 1, by linear_combination (-1 : ℤ) * F⟩
    all_goals
      have hBe : B % 2 = 0 := by omega
      rcases hAc with hA | hA | hA
      · subst hA
        have key : (p + 1) * (2 * p - 1 - N) = B - 2 := by linear_combination F
        rcases (by omega : 2 * p - 1 - N ≤ -1 ∨ 2 * p - 1 - N = 0 ∨ 1 ≤ 2 * p - 1 - N)
          with h | h | h
        · have := mul_le_mul_of_nonneg_left h hp0; omega
        · omega
        · have := mul_le_mul_of_nonneg_left h hp0; omega
      all_goals exact parEE (A / 2) (B / 2) (by omega) (by omega)
  · -- (2,1)
    rcases hAc with hA | hA | hA <;> rcases hBc with hB | hB | hB
    · -- A = 1, B = 1
      subst hA; subst hB; rw [hr, hN'] at F; ring_nf at F; omega
    all_goals try (exact parEE (A / 2) (B / 2) (by omega) (by omega))
    · -- A = 1, B even
      subst hA
      have key : p * (2 * p + 1 - B - N) = N - 1 := by linear_combination F
      rcases (by omega : 2 * p + 1 - B - N ≤ 0 ∨ 2 * p + 1 - B - N = 1 ∨
          2 ≤ 2 * p + 1 - B - N) with h | h | h
      · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ p) h; linarith
      · rw [h] at key; linarith
      · have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℤ) ≤ p); omega
    · -- A = 1, B ≡ 0 mod 4
      subst hA
      have key : p * (2 * p + 1 - B - N) = N - 1 := by linear_combination F
      rcases (by omega : 2 * p + 1 - B - N ≤ 0 ∨ 2 * p + 1 - B - N = 1 ∨
          2 ≤ 2 * p + 1 - B - N) with h | h | h
      · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ p) h; linarith
      · rw [h] at key; linarith
      · have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℤ) ≤ p); omega
    · -- A = 2, B = 1
      subst hA; subst hB
      have key : (p + 1) * (N - 3 * p + 3) = 4 := by linear_combination (-1 : ℤ) * F
      rcases (by omega : N - 3 * p + 3 ≤ 0 ∨ N - 3 * p + 3 = 1 ∨ 2 ≤ N - 3 * p + 3)
        with h | h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hp0 h; linarith
      · rw [h] at key; omega
      · have := mul_le_mul_of_nonneg_left h hp0; linarith
    · -- A ≡ 0 mod 4, B = 1
      subst hB
      obtain ⟨A', hA'⟩ : ∃ A', A = 4 * A' := ⟨A / 4, by omega⟩
      rw [hA', hr, hN'] at F; ring_nf at F; omega
  · -- (2,2)
    rcases hAc with hA | hA | hA <;> rcases hBc with hB | hB | hB
    · subst hA; subst hB; rw [hr, hN'] at F; ring_nf at F; omega
    all_goals try (exact parEE (A / 2) (B / 2) (by omega) (by omega))
    · subst hA
      have : (2 - B) * p ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg p)
      nlinarith
    · subst hA
      have : (2 - B) * p ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg p)
      nlinarith
    all_goals
      subst hB
      have key : (p + 1) * (N - A * (p - 1) - 1) = A := by linear_combination (-1 : ℤ) * F
      have hW1 : 1 ≤ N - A * (p - 1) - 1 := by
        by_contra hc; push_neg at hc
        have := mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith : N - A * (p - 1) - 1 ≤ 0)
        linarith
      have hN2 : N = (N - A * (p - 1) - 1) * p ^ 2 + 1 := by
        linear_combination (-(p - 1)) * key
      have hWo : (N - A * (p - 1) - 1) % 2 = 1 := by
        generalize N - A * (p - 1) - 1 = W at hN2
        rw [hr, hN'] at hN2; ring_nf at hN2; omega
      rcases hWodd _ hWo ⟨p + 1, by linear_combination -key⟩ with hW | hW
      · rw [hW] at hN2; rw [hr, hN'] at hN2; ring_nf at hN2; omega
      · omega

set_option maxHeartbeats 4000000 in
theorem caseC_m2 {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k)
    (hpM : p + 3 ≤ 2 ^ (k + 1)) : ¬ IsHybrid (2 ^ k * p ^ 2) := by
  rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have hp3 : (3 : ℤ) ≤ p := by
    have := hp.two_le; have : (3 : ℕ) ≤ p := by omega
    exact_mod_cast this
  have hp1 : (p : ℤ) - 1 ≠ 0 := by linarith
  have F : (2 : ℤ) ^ a * p ^ i - 2 ^ b * p ^ j
      = 2 ^ (k + 1) * ((p : ℤ) + 1) - p ^ 2 - p - 1 := by
    apply mul_left_cancel₀ hp1
    linear_combination (-1 : ℤ) * E
  have hpodd : (p : ℤ) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    omega
  have hpN : (p : ℤ) + 3 ≤ 2 ^ (k + 1) := by exact_mod_cast hpM
  have hN : ((2 : ℤ) ^ (k + 1)) % 4 = 0 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show k' + 1 + 1 = k' + 2 by omega, pow_add]; norm_num
  have h2pow : ∀ c : ℕ, c ≤ k → 1 ≤ (2 : ℤ) ^ c ∧ 2 * 2 ^ c ≤ (2 : ℤ) ^ (k + 1) ∧
      ((2 : ℤ) ^ c = 1 ∨ (2 : ℤ) ^ c = 2 ∨ (2 : ℤ) ^ c % 4 = 0) := by
    intro c hc
    refine ⟨one_le_pow₀ (by norm_num), ?_, ?_⟩
    · rw [pow_succ]; have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hc; linarith
    · rcases c with _ | _ | c
      · left; norm_num
      · right; left; norm_num
      · right; right
        rw [show c + 1 + 1 = c + 2 by omega, pow_add]; norm_num [Int.mul_emod_left]
  obtain ⟨hA1, hA2, hAc⟩ := h2pow a ha
  obtain ⟨hB1, hB2, hBc⟩ := h2pow b hb
  have hpdiv : ¬ (p : ℤ) ∣ 2 ^ (k + 1) * ((p : ℤ) + 1) := by
    intro h
    have hc : (2 : ℤ) ^ (k + 1) * ((p : ℤ) + 1) = ((2 ^ (k + 1) * (p + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hc] at h
    rcases (Nat.Prime.dvd_mul hp).1 (Int.natCast_dvd_natCast.mp h) with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
      have := Nat.le_of_dvd (by norm_num) h1; have := hp.two_le; omega
  have hWodd : ∀ W : ℤ, W % 2 = 1 → W ∣ (2 : ℤ) ^ a → W = 1 ∨ W = -1 := by
    intro W hW hd
    have hd' : W.natAbs ∣ 2 ^ a := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa [Int.natAbs_pow] using this
    obtain ⟨c, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd'
    rcases Int.natAbs_eq W with h | h <;> rcases c with _ | c
    · left; rw [h, he]; norm_num
    · rw [he, pow_succ] at h; generalize 2 ^ c = q at h; omega
    · right; rw [h, he]; norm_num
    · rw [he, pow_succ] at h; generalize 2 ^ c = q at h; omega
  exact m2_core p _ _ _ i j hi hj hp3 hpodd hpN hN hA1 hA2 hB1 hB2 hAc hBc hpdiv hWodd F

/-- Complete answer for `m = 2`: `2^k p^2` is hybrid iff `p = 2^(k+1) - 1`. -/
theorem m2_complete {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    IsHybrid (2 ^ k * p ^ 2) ↔ p + 1 = 2 ^ (k + 1) := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
  have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rcases (by omega : 2 ^ (k + 1) < p ∨ p + 1 = 2 ^ (k + 1) ∨ p + 3 ≤ 2 ^ (k + 1)) with h | h | h
  · constructor
    · intro hh; exact absurd hh (caseA hp hodd hk le_rfl h)
    · intro h'; omega
  · exact ⟨fun _ => h, fun _ => (caseB hp hk le_rfl h).2 (Or.inl rfl)⟩
  · constructor
    · intro hh; exact absurd hh (caseC_m2 hp hodd hk h)
    · intro h'; omega


/-! ## The case `m = 3` with `p + 3 ≤ 2^(k+1)` -/

lemma two_adic_lt {a b v : ℕ} {X Y Z : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1)
    (h : 2 ^ a * X + 2 ^ v * Z = 2 ^ b * Y) (hav : a < v) : b = a := by
  obtain ⟨d, rfl⟩ : ∃ d, v = a + d + 1 := ⟨v - a - 1, by omega⟩
  rcases lt_trichotomy b a with hb | hb | hb
  · obtain ⟨e, rfl⟩ : ∃ e, a = b + e + 1 := ⟨a - b - 1, by omega⟩
    have h' : 2 ^ b * (2 * (2 ^ e * X + 2 ^ (e + 1 + d) * Z)) = 2 ^ b * Y := by
      rw [← h]; ring
    have := mul_left_cancel₀ (by positivity) h'
    omega
  · exact hb
  · obtain ⟨e, rfl⟩ : ∃ e, b = a + e + 1 := ⟨b - a - 1, by omega⟩
    have h' : 2 ^ a * (X + 2 * (2 ^ d * Z)) = 2 ^ a * (2 * (2 ^ e * Y)) := by
      have : 2 ^ a * (X + 2 * (2 ^ d * Z)) = 2 ^ a * X + 2 ^ (a + d + 1) * Z := by ring
      rw [this, h]; ring
    have := mul_left_cancel₀ (by positivity) h'
    omega

/-- 2-adic comparison: `2^a X + 2^v Z = 2^b Y` with `X, Y, Z` odd. -/
lemma two_adic {a b v : ℕ} {X Y Z : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1) (hZ : Z % 2 = 1)
    (h : 2 ^ a * X + 2 ^ v * Z = 2 ^ b * Y) :
    (a < v → b = a) ∧ (v < a → b = v) ∧ (a = v → v < b) := by
  refine ⟨two_adic_lt hX hY h, fun hva => two_adic_lt (a := v) (v := a) (Z := X) hZ hY (by rw [← h]; ring) hva, ?_⟩
  rintro rfl
  refine lt_of_not_le (fun hb => ?_)
  rcases lt_or_eq_of_le hb with hb | rfl
  · obtain ⟨e, rfl⟩ : ∃ e, a = b + e + 1 := ⟨a - b - 1, by omega⟩
    have h' : 2 ^ b * (2 * (2 ^ e * (X + Z))) = 2 ^ b * Y := by rw [← h]; ring
    have := mul_left_cancel₀ (by positivity) h'
    omega
  · have h' : 2 ^ b * (X + Z) = 2 ^ b * Y := by rw [← h]; ring
    have := mul_left_cancel₀ (by positivity) h'
    omega

/-- `p * m` strictly between `0` and `p` is impossible. -/
lemma no_mult_between {p m x : ℤ} (hp : 0 < p) (h : x = p * m) (h0 : 0 < x) (h1 : x < p) :
    False := by
  rcases (by omega : m ≤ 0 ∨ 1 ≤ m) with hm | hm
  · have := mul_nonpos_of_nonneg_of_nonpos hp.le hm; linarith
  · have := mul_le_mul_of_nonneg_left hm hp.le; linarith

/-- A multiple of `p` in `(0, 2p)` equals `p`. -/
lemma mult_eq_p {p m x : ℤ} (hp : 0 < p) (h : x = p * m) (h0 : 0 < x) (h1 : x < 2 * p) :
    x = p := by
  rcases (by omega : m ≤ 0 ∨ m = 1 ∨ 2 ≤ m) with hm | hm | hm
  · have := mul_nonpos_of_nonneg_of_nonpos hp.le hm; linarith
  · rw [h, hm, mul_one]
  · have := mul_le_mul_of_nonneg_left hm hp.le; linarith

set_option maxHeartbeats 8000000 in
/-- Integer core of the `m = 3` small-`p` case. -/
lemma m3_core (p A B o : ℤ) (a b c t i j : ℕ) (hA : A = 2 ^ a) (hB : B = 2 ^ b)
    (hc : 1 ≤ c) (hB2 : 2 * B ≤ 2 ^ c * A)
    (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hpN : p + 3 ≤ 2 ^ c * A)
    (ho : p + 1 = 2 ^ t * o) (hoodd : o % 2 = 1) (hi : i ≤ 3) (hj : j ≤ 3)
    (F : A * p ^ i - B * p ^ j
      = 2 ^ c * A * (p ^ 2 + p + 1) - (p ^ 3 + p ^ 2 + p + 1)) :
    p = 3 ∧ 2 ^ c * A = 64 := by
  have hp0 : (0 : ℤ) < p := by linarith
  have hA1 : (1 : ℤ) ≤ A := by rw [hA]; exact one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℤ) ≤ B := by rw [hB]; exact one_le_pow₀ (by norm_num)
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hG : (2 : ℤ) ^ (c' + 1) = 2 * 2 ^ c' := by ring
  have hG1 : (1 : ℤ) ≤ 2 ^ c' := one_le_pow₀ (by norm_num)
  have hA2 : 2 * A ≤ 2 ^ (c' + 1) * A := by rw [hG]; nlinarith
  -- 2-adic data of p + 1 and R = (p+1)(p^2+1)
  obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
  have hopos : 0 < o := by
    refine lt_of_not_le (fun hc0 => ?_)
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℤ) ≤ 2 ^ t) hc0
    linarith
  have ht1 : 1 ≤ t := by
    rcases t with _ | t
    · simp at ho; omega
    · omega
  have h2t : (2 : ℤ) ^ t ≤ p + 1 := by
    rw [ho]; nlinarith [(by positivity : (0 : ℤ) < 2 ^ t)]
  have h2o : 2 * o ≤ p + 1 := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have : (1 : ℤ) ≤ 2 ^ t' := one_le_pow₀ (by norm_num)
    rw [ho, pow_succ]; nlinarith
  set R' : ℤ := o * (2 * r ^ 2 + 2 * r + 1) with hR'
  have hRR : (p + 1) * (p ^ 2 + 1) = 2 ^ (t + 1) * R' := by
    have hsq : p ^ 2 + 1 = 2 * (2 * r ^ 2 + 2 * r + 1) := by rw [hr]; ring
    rw [ho, hsq, hR']; ring
  have hR'odd : R' % 2 = 1 := by
    rw [hR', Int.mul_emod, hoodd]
    have : (2 * r ^ 2 + 2 * r + 1) % 2 = 1 := by omega
    rw [this]; norm_num
  have h2R' : 2 * R' = o * (p ^ 2 + 1) := by rw [hR', hr]; ring
  -- size facts
  have hbigN : 2 ^ (c' + 1) * A * p < 2 * (2 ^ (c' + 1) * A * (p ^ 2 + p + 1) - (p ^ 3 + p ^ 2 + p + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hpN (by positivity : (0 : ℤ) ≤ 2 * p ^ 2 + p + 2)]
  interval_cases i
  · -- i = 0
    have : 0 < B * p ^ j := by positivity
    nlinarith
  · -- i = 1
    have : 0 < B * p ^ j := by positivity
    nlinarith
  · -- i = 2 : first N < 2p
    have hBpj : 0 < B * p ^ j := by positivity
    have hN2p : 2 ^ (c' + 1) * A < 2 * p := by
      refine lt_of_not_le (fun hc0 => ?_)
      nlinarith [mul_le_mul_of_nonneg_right hc0 (by positivity : (0 : ℤ) ≤ p ^ 2 + 2 * p + 2)]
    interval_cases j
    · -- j = 0
      simp only [pow_zero, mul_one] at F
      have key : (A - (2 ^ (c' + 1) * A - p)) * p ^ 2
          = (2 ^ (c' + 1) * A - p) * (p + 1) + B - 1 := by linear_combination F
      have hpos : 0 < (2 ^ (c' + 1) * A - p) * (p + 1) + B - 1 := by nlinarith
      rcases (by omega : A - (2 ^ (c' + 1) * A - p) ≤ 0 ∨ A - (2 ^ (c' + 1) * A - p) = 1 ∨
          2 ≤ A - (2 ^ (c' + 1) * A - p)) with h | h | h
      · have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p); linarith
      · rw [h] at key; nlinarith
      · have := mul_le_mul_of_nonneg_right h (sq_nonneg p); nlinarith
    · simp only [pow_one] at F
      have hdv : 2 ^ (c' + 1) * A - 1 = p * (A * p - B - 2 ^ (c' + 1) * A * p
          - 2 ^ (c' + 1) * A + p ^ 2 + p + 1) := by linear_combination (-1 : ℤ) * F
      have := mult_eq_p hp0 hdv (by linarith) (by linarith)
      linarith
    · have hdv : 2 ^ (c' + 1) * A - 1 = p * (A * p - B * p - 2 ^ (c' + 1) * A * p
          - 2 ^ (c' + 1) * A + p ^ 2 + p + 1) := by linear_combination (-1 : ℤ) * F
      have := mult_eq_p hp0 hdv (by linarith) (by linarith)
      linarith
    · have hdv : 2 ^ (c' + 1) * A - 1 = p * (A * p - B * p ^ 2 - 2 ^ (c' + 1) * A * p
          - 2 ^ (c' + 1) * A + p ^ 2 + p + 1) := by linear_combination (-1 : ℤ) * F
      have := mult_eq_p hp0 hdv (by linarith) (by linarith)
      linarith
  · -- i = 3
    have hpos3 : 0 < A * p ^ 3 - B * p ^ j := by rw [F]; nlinarith
    have hpj : ∀ n : ℕ, p ^ n % 2 = 1 := fun n =>
      Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr hpodd))
    have K : B * p ^ j = A + 1 + (p - A * (2 ^ (c' + 1) + 1 - p)) * (p ^ 2 + p + 1) := by
      linear_combination (-1 : ℤ) * F
    have hRpos : (0 : ℤ) < (p + 1) * (p ^ 2 + 1) := by positivity
    have h2t1 : (2 : ℤ) ^ (t + 1) = 2 * 2 ^ t := by ring
    rcases (by omega : p - A * (2 ^ (c' + 1) + 1 - p) = 0 ∨
        p - A * (2 ^ (c' + 1) + 1 - p) ≤ -1 ∨ 1 ≤ p - A * (2 ^ (c' + 1) + 1 - p)) with hT | hT | hT
    · -- T = 0
      exfalso
      rcases a with _ | a
      · simp at hA; subst hA; rw [hG] at hT; omega
      · have : p = 2 * (2 ^ a * (2 ^ (c' + 1) + 1 - p)) := by rw [hA] at hT; linear_combination hT
        omega
    · -- T ≤ -1
      exfalso
      have hu : 1 ≤ 2 ^ (c' + 1) + 1 - p := by
        refine le_of_not_lt (fun hc0 => ?_)
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ A)
          (by linarith : 2 ^ (c' + 1) + 1 - p ≤ 0)
        linarith
      have hQ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
        (by positivity : (0 : ℤ) ≤ p ^ 2 + p + 1)) (by linarith : (0 : ℤ) ≤ A)
      have hBp : 0 < B * p ^ j := by positivity
      have hAp : A * p ≤ p ^ 2 := by nlinarith
      have hAle : A ≤ p := by nlinarith
      nlinarith
    · -- T ≥ 1
      rcases (by omega : 1 ≤ 2 ^ (c' + 1) + 1 - p ∨ 2 ^ (c' + 1) + 1 - p = 0 ∨
          2 ^ (c' + 1) + 1 - p ≤ -1) with hu | hu | hu
      · -- u ≥ 1
        have hQ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
          (by positivity : (0 : ℤ) ≤ p ^ 2 + p + 1)) (by linarith : (0 : ℤ) ≤ A)
        have hBp : 0 < B * p ^ j := by positivity
        have hAp : A * p ≤ p ^ 2 := by nlinarith
        have hAle : A ≤ p := by nlinarith
        have hAu : A ≤ A * (2 ^ (c' + 1) + 1 - p) := by nlinarith
        exfalso
        interval_cases j
        · simp only [pow_zero, mul_one] at K
          have hTQ : (p ^ 2 + p + 1) ≤ (p - A * (2 ^ (c' + 1) + 1 - p)) * (p ^ 2 + p + 1) := by
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hAle (by linarith : (0 : ℤ) ≤ p - 3)]
        · simp only [pow_one] at K
          have hm : A + 1 + (p - A * (2 ^ (c' + 1) + 1 - p))
              = p * (B - (p - A * (2 ^ (c' + 1) + 1 - p)) * (p + 1)) := by linear_combination (-1 : ℤ) * K
          have hEq := mult_eq_p hp0 hm (by linarith) (by linarith)
          have h1 : A * (2 ^ (c' + 1) + 1 - p - 1) = 1 := by linarith
          have hA1' : A = 1 := by
            rcases (by omega : 2 ^ (c' + 1) + 1 - p - 1 ≤ 0 ∨ 1 ≤ 2 ^ (c' + 1) + 1 - p - 1)
              with h | h
            · nlinarith
            · nlinarith
          rw [hA1'] at h1 hpN
          linarith
        · have hm : A + 1 + (p - A * (2 ^ (c' + 1) + 1 - p))
              = p * (B * p - (p - A * (2 ^ (c' + 1) + 1 - p)) * (p + 1)) := by
            linear_combination (-1 : ℤ) * K
          have hEq := mult_eq_p hp0 hm (by linarith) (by linarith)
          have h2 : p * ((p - A * (2 ^ (c' + 1) + 1 - p)) + 1)
              = p * (p * (B - (p - A * (2 ^ (c' + 1) + 1 - p)))) := by
            linear_combination (-1 : ℤ) * K - hEq
          have h3 := mul_left_cancel₀ (ne_of_gt hp0) h2
          exact no_mult_between hp0 h3 (by linarith) (by linarith)
        · have hm : A + 1 + (p - A * (2 ^ (c' + 1) + 1 - p))
              = p * (B * p ^ 2 - (p - A * (2 ^ (c' + 1) + 1 - p)) * (p + 1)) := by
            linear_combination (-1 : ℤ) * K
          have hEq := mult_eq_p hp0 hm (by linarith) (by linarith)
          have h2 : p * ((p - A * (2 ^ (c' + 1) + 1 - p)) + 1)
              = p * (p * (B * p - (p - A * (2 ^ (c' + 1) + 1 - p)))) := by
            linear_combination (-1 : ℤ) * K - hEq
          have h3 := mul_left_cancel₀ (ne_of_gt hp0) h2
          exact no_mult_between hp0 h3 (by linarith) (by linarith)
      · -- u = 0 : 2^(c'+1) = p - 1
        have hGp : (2 : ℤ) ^ (c' + 1) = p - 1 := by linarith
        rw [hu, mul_zero, sub_zero] at K
        have K0 : 2 ^ b * p ^ j = 2 ^ a * 1 + 2 ^ (t + 1) * R' := by
          rw [← hA, ← hB, ← hRR]; linear_combination K
        have hcase : (p = 3 ∧ t = 2) ∨ (5 ≤ p ∧ t = 1 ∧ 1 ≤ c') := by
          rcases c' with _ | c''
          · left
            have hp3' : p = 3 := by norm_num at hGp; linarith
            refine ⟨hp3', ?_⟩
            rw [hp3'] at ho
            rcases t with _ | _ | _ | t
            · omega
            · norm_num at ho; omega
            · rfl
            · have : (2 : ℤ) ^ (t + 1 + 1 + 1) = 8 * 2 ^ t := by ring
              rw [this] at ho
              have : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
              nlinarith
          · right
            have h4 : (2 : ℤ) ^ (c'' + 1 + 1) = 4 * 2 ^ c'' := by ring
            have : (1 : ℤ) ≤ 2 ^ c'' := one_le_pow₀ (by norm_num)
            refine ⟨by linarith, ?_, by omega⟩
            rcases t with _ | _ | t
            · omega
            · rfl
            · have h5 : (2 : ℤ) ^ (t + 1 + 1) = 4 * 2 ^ t := by ring
              rw [h5] at ho
              rw [h4] at hGp
              have : p + 1 = 4 * (2 ^ t * o) := by linarith
              omega
        have hX := two_adic (X := 1) (Y := p ^ j) (Z := R') (by norm_num) (hpj j) hR'odd K0.symm
        obtain ⟨hlt, hgt, heq⟩ := hX
        have hAt : a ≤ t → A ≤ p + 1 := fun h => by
          rw [hA]; exact le_trans (pow_le_pow_right₀ (by norm_num) h) h2t
        rcases lt_trichotomy a (t + 1) with hat | hat | hat
        · -- a < t+1 : B = A
          have hba := hlt hat
          have hAB : B = A := by rw [hA, hB, hba]
          have hAl := hAt (by omega)
          exfalso
          interval_cases j
          · simp only [pow_zero, mul_one] at K; rw [hAB] at K; linarith
          · simp only [pow_one] at K; rw [hAB] at K
            nlinarith [mul_le_mul_of_nonneg_right hAl (by linarith : (0 : ℤ) ≤ p - 1)]
          · rw [hAB] at K
            nlinarith [mul_le_mul_of_nonneg_right hAl (by nlinarith : (0 : ℤ) ≤ p ^ 2 - 1)]
          · rw [hAB] at hpos3; linarith
        · -- a = t+1
          have hbv := heq hat
          have hAv : A = 2 * 2 ^ t := by rw [hA, hat, pow_succ]; ring
          have hBA : A < B := by
            rw [hA, hB]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
          interval_cases j
          · exfalso; simp only [pow_zero, mul_one] at K
            rw [hGp] at hB2
            nlinarith [mul_le_mul_of_nonneg_left (show A ≤ 2 * (p + 1) by linarith)
              (by linarith : (0 : ℤ) ≤ p - 1)]
          · exfalso; simp only [pow_one] at K
            rw [hGp] at hB2
            have hBle : 2 * B ≤ (p - 1) * (2 * (p + 1)) := by
              nlinarith [mul_le_mul_of_nonneg_left (show A ≤ 2 * (p + 1) by linarith)
                (by linarith : (0 : ℤ) ≤ p - 1)]
            nlinarith
          · exfalso
            rcases hcase with ⟨hp3', ht2⟩ | ⟨hp5, ht1', -⟩
            · subst hp3'; subst ht2
              rw [hB] at K; norm_num at K hAv; rw [hAv] at K
              generalize (2 : ℤ) ^ b = X at K; omega
            · subst ht1'
              norm_num at hAv
              rw [hAv] at K
              have hm : ((B - p - 1) * p ^ 2) = p + 5 := by linear_combination K
              rcases (by omega : B - p - 1 ≤ 0 ∨ 1 ≤ B - p - 1) with h | h
              · have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p); linarith
              · have := mul_le_mul_of_nonneg_right h (sq_nonneg p); nlinarith
          · exfalso
            have : B * p ^ 3 > A * p ^ 3 := by
              apply mul_lt_mul_of_pos_right hBA (by positivity)
            linarith
        · -- a > t+1 : B = 2^(t+1)
          have hbv := hgt hat
          have hBv : B = 2 * 2 ^ t := by rw [hB, hbv, pow_succ]; ring
          have hAB : B < A := by
            rw [hA, hB]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
          interval_cases j
          · exfalso; simp only [pow_zero, mul_one] at K; linarith
          · exfalso; simp only [pow_one] at K
            nlinarith [mul_le_mul_of_nonneg_right (show B ≤ 2 * (p + 1) by linarith) hp0.le]
          · rcases hcase with ⟨hp3', ht2⟩ | ⟨hp5, ht1', -⟩
            · subst hp3'; subst ht2
              norm_num at hBv; rw [hBv] at K; norm_num at K
              refine ⟨rfl, ?_⟩
              rw [hGp]; linarith
            · exfalso; subst ht1'; norm_num at hBv; rw [hBv] at K
              nlinarith
          · exfalso
            rcases hcase with ⟨hp3', ht2⟩ | ⟨hp5, ht1', hc1⟩
            · subst hp3'; subst ht2
              norm_num at hBv; rw [hBv] at K; norm_num at K
              have hA176 : A = 176 := by linarith
              rw [hA] at hA176
              rcases (by omega : a ≤ 7 ∨ 8 ≤ a) with h | h
              · interval_cases a <;> norm_num at hA176
              · have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) h
                norm_num at this; linarith
            · subst ht1'; norm_num at hBv; rw [hBv] at K
              -- A = 2^(c'+1) * (3p^2+2p+1)
              have hAX : A = 2 ^ (c' + 1) * (3 * p ^ 2 + 2 * p + 1) := by
                rw [hGp]; linear_combination (-1 : ℤ) * K
              obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 1 := ⟨c' - 1, by omega⟩
              have hq : p = 4 * 2 ^ c'' + 1 := by
                have : (2 : ℤ) ^ (c'' + 1 + 1) = 4 * 2 ^ c'' := by ring
                linarith
              have hX8 : (3 * p ^ 2 + 2 * p + 1) % 8 = 6 := by
                rw [hq]; generalize (2 : ℤ) ^ c'' = q; ring_nf; omega
              have hac : c'' + 1 + 1 ≤ a := by
                refine le_of_not_lt (fun hc0 => ?_)
                have h1 : (2 : ℤ) ^ a < 2 ^ (c'' + 1 + 1) := pow_lt_pow_right₀ (by norm_num) hc0
                have h2 : (2 : ℤ) ^ (c'' + 1 + 1) ≤ 2 ^ (c'' + 1 + 1) * (3 * p ^ 2 + 2 * p + 1) := by
                  have : (0 : ℤ) < 2 ^ (c'' + 1 + 1) := by positivity
                  nlinarith
                rw [hA] at hAX; linarith
              obtain ⟨e, rfl⟩ : ∃ e, a = c'' + 1 + 1 + e := ⟨a - (c'' + 1 + 1), by omega⟩
              rw [hA, pow_add] at hAX
              have he := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (c'' + 1 + 1) ≠ 0) hAX
              rw [← he] at hX8
              rcases e with _ | _ | _ | e
              · norm_num at hX8
              · norm_num at hX8
              · norm_num at hX8
              · have : (2 : ℤ) ^ (e + 1 + 1 + 1) = 8 * 2 ^ e := by ring
                rw [this] at hX8; omega
      · -- u ≤ -1 : w = p - 1 - 2^(c'+1) ≥ 1
        exfalso
        have hw1 : 1 ≤ p - 1 - 2 ^ (c' + 1) := by linarith
        have hwe : (p - 1 - 2 ^ (c' + 1)) % 2 = 0 := by rw [hG]; omega
        have hw2 : 2 ≤ p - 1 - 2 ^ (c' + 1) := by omega
        have KM : B * p ^ j = A * (1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1))
            + (p + 1) * (p ^ 2 + 1) := by linear_combination K
        have hQ : A * (p ^ 2 + p + 1) ≤ A * ((p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith
        have hB2' : 2 * B ≤ (p - 1 - (p - 1 - 2 ^ (c' + 1))) * A := by linarith
        interval_cases j
        · simp only [pow_zero, mul_one] at KM; nlinarith
        · simp only [pow_one] at KM
          nlinarith [mul_le_mul_of_nonneg_right hB2' hp0.le]
        · -- j = 2
          have hBA : A < B := by
            refine lt_of_not_le (fun hc0 => ?_)
            nlinarith [mul_le_mul_of_nonneg_right hc0 (sq_nonneg p)]
          have hw3 : 3 * (p - 1 - 2 ^ (c' + 1)) < p - 1 := by
            have h1 : A * (p - 1 - 2 ^ (c' + 1)) < B := by
              refine lt_of_not_le (fun hc0 => ?_)
              nlinarith [mul_le_mul_of_nonneg_right hc0 (sq_nonneg p)]
            nlinarith
          have hXodd : (1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) % 2 = 1 := by
            obtain ⟨w', hw'⟩ : ∃ w', p - 1 - 2 ^ (c' + 1) = 2 * w' := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hwe)).symm⟩
            rw [hw']; generalize w' * (p ^ 2 + p + 1) = z; ring_nf; omega
          have K2 : 2 ^ a * (1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) + 2 ^ (t + 1) * R'
              = 2 ^ b * p ^ 2 := by rw [← hA, ← hB, ← hRR]; linarith
          obtain ⟨hlt, hgt, heq⟩ := two_adic hXodd (hpj 2) hR'odd K2
          rcases lt_trichotomy a (t + 1) with hat | hat | hat
          · have := hlt hat; rw [hA, hB, this] at hBA; linarith
          · have hbv := heq hat
            obtain ⟨e, rfl⟩ : ∃ e, b = t + 1 + e := ⟨b - (t + 1), by omega⟩
            rw [hat, pow_add] at K2
            have E3 : 1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1) + R' = 2 ^ e * p ^ 2 := by
              apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (t + 1) ≠ 0)
              linear_combination K2
            have hdv : 2 + 2 * (p - 1 - 2 ^ (c' + 1)) + o
                = p * (2 * 2 ^ e * p - 2 * (p - 1 - 2 ^ (c' + 1)) * (p + 1) - o * p) := by
              linear_combination 2 * E3 - h2R'
            have hEq := mult_eq_p hp0 hdv (by linarith) (by linarith)
            have h4 : p * (p * (p - 1 - 2 * 2 ^ e) - 1 - o) = 0 := by
              linear_combination 2 * E3 - h2R' - (p ^ 2 + p + 1) * hEq
            rcases mul_eq_zero.mp h4 with h | h
            · linarith
            · exact no_mult_between hp0 (show 1 + o = p * (p - 1 - 2 * 2 ^ e) by linarith)
                (by linarith) (by omega)
          · have := hgt hat; rw [hA, hB, this] at hBA
            have : (2 : ℤ) ^ (t + 1) < 2 ^ a := pow_lt_pow_right₀ (by norm_num) hat
            linarith
        · -- j = 3
          have hAB : B < A := by
            refine lt_of_not_le (fun hc0 => ?_)
            nlinarith [mul_le_mul_of_nonneg_right hc0 (by positivity : (0 : ℤ) ≤ p ^ 3)]
          have hXodd : (1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) % 2 = 1 := by
            obtain ⟨w', hw'⟩ : ∃ w', p - 1 - 2 ^ (c' + 1) = 2 * w' := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hwe)).symm⟩
            rw [hw']; generalize w' * (p ^ 2 + p + 1) = z; ring_nf; omega
          have K3 : 2 ^ a * (1 + (p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) + 2 ^ (t + 1) * R'
              = 2 ^ b * p ^ 3 := by rw [← hA, ← hB, ← hRR]; linarith
          obtain ⟨hlt, hgt, heq⟩ := two_adic hXodd (hpj 3) hR'odd K3
          rcases lt_trichotomy a (t + 1) with hat | hat | hat
          · have := hlt hat; rw [hA, hB, this] at hAB; linarith
          · have := heq hat; rw [hA, hB] at hAB
            have : (2 : ℤ) ^ a < 2 ^ b := pow_lt_pow_right₀ (by norm_num) (by omega)
            linarith
          · have hbv := hgt hat
            have hBv : B = 2 * 2 ^ t := by rw [hB, hbv, pow_succ]; ring
            have hmQ : A - B + 1 = (p ^ 2 + p + 1) *
                (B * (p - 1) - p - A * (p - 1 - 2 ^ (c' + 1))) := by
              linear_combination (-1 : ℤ) * KM
            have hBle : B ≤ 2 * (p + 1) := by linarith
            have hQ2 : (p + 1) * p ^ 3 < (p ^ 2 + p + 1) * (p ^ 2 + p + 1) := by nlinarith
            have hAQ : A * (p ^ 2 + p + 1) < (p ^ 2 + p + 1) * (p ^ 2 + p + 1) := by
              have h1 : 2 * (A * (p ^ 2 + p + 1)) ≤ A * ((p - 1 - 2 ^ (c' + 1)) * (p ^ 2 + p + 1)) := by
                apply le_trans _ (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hw2 (by positivity)) (by linarith))
                linarith
              nlinarith [mul_le_mul_of_nonneg_right hBle (by positivity : (0 : ℤ) ≤ p ^ 3)]
            have hAQ' : A < p ^ 2 + p + 1 := lt_of_mul_lt_mul_right hAQ (by positivity)
            exact no_mult_between (by positivity) hmQ (by linarith) (by linarith)


set_option maxHeartbeats 4000000 in
theorem caseC_m3 {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k)
    (hpM : p + 3 ≤ 2 ^ (k + 1)) (h : IsHybrid (2 ^ k * p ^ 3)) : p = 3 ∧ k = 5 := by
  obtain ⟨d₁, d₂, h₁, h₂, -, hσ⟩ := h
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have hp3 : (3 : ℤ) ≤ p := by
    have := hp.two_le; have : (3 : ℕ) ≤ p := by omega
    exact_mod_cast this
  have hp1 : (p : ℤ) - 1 ≠ 0 := by linarith
  have hN : (2 : ℤ) ^ (k + 1) = 2 ^ (k + 1 - a) * 2 ^ a := by
    rw [← pow_add]; congr 1; omega
  have F : (2 : ℤ) ^ a * p ^ i - 2 ^ b * p ^ j
      = 2 ^ (k + 1 - a) * 2 ^ a * ((p : ℤ) ^ 2 + p + 1) - (p ^ 3 + p ^ 2 + p + 1) := by
    apply mul_left_cancel₀ hp1
    rw [← hN]
    linear_combination (-1 : ℤ) * E
  have hpodd : (p : ℤ) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    omega
  obtain ⟨t, o, hodvd, hto⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have ho : (p : ℤ) + 1 = 2 ^ t * o := by exact_mod_cast hto
  have hoodd : (o : ℤ) % 2 = 1 := by
    have : o % 2 = 1 := Nat.two_dvd_ne_zero.mp hodvd
    omega
  have hB2 : 2 * (2 : ℤ) ^ b ≤ 2 ^ (k + 1 - a) * 2 ^ a := by
    rw [← hN, pow_succ]
    have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hb
    linarith
  have hpN : (p : ℤ) + 3 ≤ 2 ^ (k + 1 - a) * 2 ^ a := by rw [← hN]; exact_mod_cast hpM
  obtain ⟨h3, h64⟩ := m3_core (p : ℤ) (2 ^ a) (2 ^ b) (o : ℤ) a b (k + 1 - a) t i j rfl rfl
    (by omega) hB2 hp3 hpodd hpN ho hoodd hi hj F
  rw [← hN] at h64
  refine ⟨by exact_mod_cast h3, ?_⟩
  have h6 : (2 : ℕ) ^ (k + 1) = 2 ^ 6 := by
    have : (2 : ℕ) ^ (k + 1) = 64 := by exact_mod_cast h64
    rw [this]; norm_num
  have := Nat.pow_right_injective (le_refl 2) h6
  omega

/-- Complete answer for `m = 3`: `2^k p^3` is hybrid iff `n = 54` or `n = 864`. -/
theorem m3_complete {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    IsHybrid (2 ^ k * p ^ 3) ↔ p = 3 ∧ (k = 1 ∨ k = 5) := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
  have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  constructor
  · intro hh
    rcases (by omega : 2 ^ (k + 1) < p ∨ p + 1 = 2 ^ (k + 1) ∨ p + 3 ≤ 2 ^ (k + 1)) with h | h | h
    · exact absurd hh (caseA hp hodd hk (by norm_num) h)
    · have := (caseB hp hk (by norm_num) h).1 hh
      omega
    · obtain ⟨h3, h5⟩ := caseC_m3 hp hodd hk h hh
      exact ⟨h3, Or.inr h5⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact (caseB hp le_rfl (by norm_num) (by norm_num)).2 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact ⟨864, 72, by norm_num, by norm_num, by norm_num,
        (key_iff (d₁ := 864) (d₂ := 72) hp hodd).2 (by norm_num)⟩

/-! ## The prime `p = 3`, every exponent `m ≥ 2` -/

lemma two_adic_bound {B M : ℕ} (hM : 1 ≤ M) (h : 2 ^ B ∣ 3 ^ M - 1) : 2 ^ B ≤ 4 * M := by
  have h3 : 3 ≤ 3 ^ M := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have hne : 3 ^ M - 1 ≠ 0 := by omega
  rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
  · have key := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) (n := M) (by omega) ⟨t, ht⟩
    rw [one_pow, show (3 : ℕ) + 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow,
      show (3 : ℕ) - 1 = 2 by norm_num, padicValNat_self] at key
    have hB : B ≤ padicValNat 2 (3 ^ M - 1) := (padicValNat_dvd_iff_le hne).1 h
    have hv : 2 ^ (padicValNat 2 M) ≤ M := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    calc 2 ^ B ≤ 2 ^ (2 + padicValNat 2 M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ (padicValNat 2 M) := by ring
      _ ≤ 4 * M := by omega
  · have hmod : 3 ^ M % 4 = 3 := by
      rw [ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    by_cases hB : B ≤ 1
    · interval_cases B <;> omega
    · exfalso
      have h4 : 4 ∣ 3 ^ M - 1 :=
        dvd_trans (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h
      omega

lemma three_adic_bound {j K : ℕ} (hK : 1 ≤ K) (hj : 1 ≤ j) (h : 3 ^ j ∣ 2 ^ K - 1) :
    2 * 3 ^ j ≤ 3 * K := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hne : 2 ^ K - 1 ≠ 0 := by omega
  rcases Nat.even_or_odd K with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hK4 : 2 ^ K - 1 = 4 ^ n - 1 ^ n := by
      rw [hn, ← two_mul, pow_mul, one_pow]; norm_num
    have key := padicValNat.pow_sub_pow (p := 3) (by decide) (x := 4) (y := 1) (by norm_num)
      (by norm_num) (by norm_num) (n := n) (by omega)
    rw [← hK4, show (4 : ℕ) - 1 = 3 by norm_num, padicValNat_self] at key
    have hjv : j ≤ padicValNat 3 (2 ^ K - 1) := (padicValNat_dvd_iff_le hne).1 h
    have hv : 3 ^ (padicValNat 3 n) ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have : 3 ^ j ≤ 3 ^ (1 + padicValNat 3 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at this
    omega
  · exfalso
    have hmod : 2 ^ K % 3 = 2 := by
      rw [hn, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have h3 : 3 ∣ 2 ^ K - 1 :=
      dvd_trans (by simpa using pow_dvd_pow 3 hj) h
    omega

lemma pow2_big (K : ℕ) (h : 9 ≤ K) : 6 * K ^ 2 ≤ 2 ^ K := by
  induction K, h using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    calc 6 * (K + 1) ^ 2 ≤ 12 * K ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ K := by omega
      _ = 2 ^ (K + 1) := by ring

lemma pow3_big (M : ℕ) (h : 5 ≤ M) : 6 * M ^ 2 ≤ 3 ^ M := by
  induction M, h using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    calc 6 * (M + 1) ^ 2 ≤ 18 * M ^ 2 := by nlinarith
      _ ≤ 3 * 3 ^ M := by omega
      _ = 3 ^ (M + 1) := by ring

/-- The only solution of `2^B 3^j + 1 = 3^M + 2^K` in the needed range. -/
lemma E1_solve {B K M j : ℕ} (hK : 3 ≤ K) (hM : 3 ≤ M) (hB : B ≤ K) (hj : j < M)
    (E : 2 ^ B * 3 ^ j + 1 = 3 ^ M + 2 ^ K) : K = 6 ∧ M = 4 ∧ B = 4 ∧ j = 2 := by
  have h2K : 2 ^ B ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hB
  have h3M : 27 ≤ 3 ^ M := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have h8 : 8 ≤ 2 ^ K := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp at E; omega
    · omega
  have hd2 : 2 ^ B ∣ 3 ^ M - 1 := by
    have e1 : 3 ^ M - 1 + 2 ^ K = 2 ^ B * 3 ^ j := by omega
    have h1 : 2 ^ B ∣ 3 ^ M - 1 + 2 ^ K := by rw [e1]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (pow_dvd_pow 2 hB)).mp h1
  have hd3 : 3 ^ j ∣ 2 ^ K - 1 := by
    have e1 : 2 ^ K - 1 + 3 ^ M = 2 ^ B * 3 ^ j := by omega
    have h1 : 3 ^ j ∣ 2 ^ K - 1 + 3 ^ M := by rw [e1]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_left (pow_dvd_pow 3 hj.le)).mp h1
  have hb2 := two_adic_bound (by omega) hd2
  have hb3 := three_adic_bound (by omega) hj1 hd3
  have hprod : 2 * (2 ^ B * 3 ^ j) ≤ 12 * (M * K) := by
    calc 2 * (2 ^ B * 3 ^ j) = 2 ^ B * (2 * 3 ^ j) := by ring
      _ ≤ (4 * M) * (3 * K) := Nat.mul_le_mul hb2 hb3
      _ = 12 * (M * K) := by ring
  have hKb : 2 ^ K < 6 * (M * K) := by omega
  have hMb : 3 ^ M < 6 * (M * K) := by omega
  have hKM : K ≤ 8 ∧ M ≤ 8 := by
    rcases le_or_lt M K with h | h
    · have : K ≤ 8 := by
        by_contra! hc
        have := pow2_big K hc
        have : M * K ≤ K * K := Nat.mul_le_mul_right K h
        nlinarith
      omega
    · have : M ≤ 4 := by
        by_contra! hc
        have := pow3_big M hc
        have : M * K ≤ M * M := Nat.mul_le_mul_left M h.le
        nlinarith
      omega
  have hjj : j ≤ 2 := by
    by_contra! hc
    have : 3 ^ 3 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hBB : B ≤ 5 := by
    by_contra! hc
    have : 2 ^ 6 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hj2 : 1 ≤ j := hj1
  obtain ⟨hK8, hM8⟩ := hKM
  interval_cases K <;> interval_cases M <;> interval_cases B <;> interval_cases j <;>
    first | omega | (norm_num at E) | (norm_num at E ⊢)

lemma p3_core (N X Y : ℤ) (i j m : ℕ) (hN : 8 ≤ N) (hm : 2 ≤ m) (hi : i ≤ m)
    (hX0 : 0 < X) (hY0 : 0 < Y) (hXN : X = N ∨ 2 * X ≤ N)
    (F : X * 3 ^ i - Y * 3 ^ j = 3 ^ m * (N - 3) - N + 1) : X = N ∧ i = m := by
  have hP : (1 : ℤ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
  have hYp : 0 < Y * 3 ^ j := by positivity
  have hXN' : X ≤ N := by rcases hXN with h | h <;> linarith
  obtain ⟨e, rfl⟩ : ∃ e, m = i + e := ⟨m - i, by omega⟩
  rw [pow_add] at F
  rcases e with _ | _ | e
  · simp only [pow_zero, mul_one] at F
    refine ⟨?_, by omega⟩
    rcases hXN with h | h
    · exact h
    · exfalso
      have hP9 : (9 : ℤ) ≤ 3 ^ i := by
        calc (9 : ℤ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
  · exfalso
    simp only [zero_add, pow_one] at F
    nlinarith [mul_le_mul_of_nonneg_right hXN' (by linarith : (0 : ℤ) ≤ 3 ^ i)]
  · exfalso
    have hQ : (9 : ℤ) ≤ 3 ^ (e + 1 + 1) := by
      calc (9 : ℤ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (e + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := mul_le_mul_of_nonneg_right hXN' (by linarith : (0 : ℤ) ≤ 3 ^ i)
    have h2 : 0 ≤ (3 ^ (e + 1 + 1) - 9) * (N - 3) := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 3 ^ i - 1) (by nlinarith : (0 : ℤ) ≤ 3 ^ (e + 1 + 1) * (N - 3) - N)]

set_option maxHeartbeats 4000000 in
theorem caseC_p3 {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (h : IsHybrid (2 ^ k * 3 ^ m)) :
    k = 5 ∧ m = 3 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  obtain ⟨d₁, d₂, h₁, h₂, -, hσ⟩ := h
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp (by norm_num)).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have F : (2 : ℤ) ^ (a + 1) * 3 ^ i - 2 ^ (b + 1) * 3 ^ j
      = 3 ^ m * (2 ^ (k + 1) - 3) - 2 ^ (k + 1) + 1 := by
    rw [pow_succ, pow_succ]; linear_combination (-1 : ℤ) * E
  have hXN : (2 : ℤ) ^ (a + 1) = 2 ^ (k + 1) ∨ 2 * 2 ^ (a + 1) ≤ (2 : ℤ) ^ (k + 1) := by
    rcases eq_or_lt_of_le ha with h | h
    · left; rw [h]
    · right
      calc 2 * (2 : ℤ) ^ (a + 1) = 2 ^ (a + 2) := by ring
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hN8 : (8 : ℤ) ≤ 2 ^ (k + 1) := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hX, rfl⟩ := p3_core _ _ _ i j m hN8 hm hi (by positivity) (by positivity) hXN F
  rw [hX] at F
  have E1 : 2 ^ (b + 1) * 3 ^ j + 1 = 3 ^ (i + 1) + 2 ^ (k + 1) := by
    have : (2 : ℤ) ^ (b + 1) * 3 ^ j + 1 = 3 ^ (i + 1) + 2 ^ (k + 1) := by
      rw [pow_succ 3 i]; linear_combination (-1 : ℤ) * F
    exact_mod_cast this
  have := E1_solve (by omega) (by omega) (by omega) (by omega) E1
  omega

/-- Complete answer for `p = 3`: `2^k 3^m` (`k ≥ 1`, `m ≥ 2`) is hybrid iff `n ∈ {18, 54, 864}`. -/
theorem p3_complete {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    IsHybrid (2 ^ k * 3 ^ m) ↔ (k = 1 ∧ (m = 2 ∨ m = 3)) ∨ (k = 5 ∧ m = 3) := by
  have hp : Nat.Prime 3 := Nat.prime_three
  rcases eq_or_lt_of_le hk with h1 | h2
  · subst h1
    rw [caseB hp le_rfl hm (by norm_num)]
    omega
  · constructor
    · intro hh
      have := caseC_p3 (by omega) hm hh
      omega
    · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
      · omega
      · exact ⟨864, 72, by norm_num, by norm_num, by norm_num,
          (key_iff (d₁ := 864) (d₂ := 72) hp (by norm_num)).2 (by norm_num)⟩

/-! ## The prime `p = 5`, every exponent `m ≥ 2`: no hybrid numbers -/

lemma two_adic_bound5 {B M : ℕ} (hM : 1 ≤ M) (h : 2 ^ B ∣ 5 ^ M - 1) : 2 ^ B ≤ 4 * M := by
  have h5 : 5 ≤ 5 ^ M := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have hne : 5 ^ M - 1 ≠ 0 := by omega
  rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
  · have key := padicValNat.pow_two_sub_pow (x := 5) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) (n := M) (by omega) ⟨t, ht⟩
    have h6 : padicValNat 2 (5 + 1) = 1 := by
      rw [show (5 : ℕ) + 1 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [one_pow, h6, show (5 : ℕ) - 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow] at key
    have hB : B ≤ padicValNat 2 (5 ^ M - 1) := (padicValNat_dvd_iff_le hne).1 h
    have hv : 2 ^ (padicValNat 2 M) ≤ M := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    calc 2 ^ B ≤ 2 ^ (2 + padicValNat 2 M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ (padicValNat 2 M) := by ring
      _ ≤ 4 * M := by omega
  · have hmod : 5 ^ M % 8 = 5 := by
      rw [ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    by_cases hB : B ≤ 2
    · interval_cases B <;> omega
    · exfalso
      have h8 : 8 ∣ 5 ^ M - 1 :=
        dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) h
      omega

lemma five_adic_bound {j K : ℕ} (hK1 : 1 ≤ K) (hj : 1 ≤ j) (h : 5 ^ j ∣ 2 ^ K - 1) :
    4 * 5 ^ j ≤ 5 * K := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : 5 ∣ 2 ^ K - 1 := dvd_trans (by simpa using pow_dvd_pow 5 hj) h
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 4 ∧ K = 4 * n + r := ⟨K / 4, K % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod K 4).symm⟩
  have hmod : 2 ^ (4 * n + r) % 5 = 2 ^ r % 5 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hpos : 1 ≤ 2 ^ (4 * n + r) := Nat.one_le_two_pow
  have hr0 : r = 0 := by
    interval_cases r
    · rfl
    all_goals (norm_num at hmod; omega)
  subst hr0
  have hn : n ≠ 0 := by omega
  have hK : 2 ^ (4 * n + 0) - 1 = 16 ^ n - 1 ^ n := by
    rw [add_zero, pow_mul, one_pow]; norm_num
  have hne : 2 ^ (4 * n + 0) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (4 * n + 0) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 * n + 0) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key := padicValNat.pow_sub_pow (p := 5) (by decide) (x := 16) (y := 1) (by norm_num)
    (by norm_num) (by norm_num) (n := n) hn
  have h15 : padicValNat 5 (16 - 1) = 1 := by
    rw [show (16 : ℕ) - 1 = 5 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [← hK, h15] at key
  have hjv : j ≤ padicValNat 5 (2 ^ (4 * n + 0) - 1) := (padicValNat_dvd_iff_le hne).1 h
  have hv : 5 ^ (padicValNat 5 n) ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have : 5 ^ j ≤ 5 ^ (1 + padicValNat 5 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at this
  omega

lemma pow2_big10 (K : ℕ) (h : 10 ≤ K) : 10 * K ^ 2 ≤ 2 ^ K := by
  induction K, h using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    calc 10 * (K + 1) ^ 2 ≤ 20 * K ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ K := by omega
      _ = 2 ^ (K + 1) := by ring

lemma pow5_big (M : ℕ) (h : 3 ≤ M) : 10 * M ^ 2 ≤ 5 ^ M := by
  induction M, h using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    calc 10 * (M + 1) ^ 2 ≤ 50 * M ^ 2 := by nlinarith
      _ ≤ 5 * 5 ^ M := by omega
      _ = 5 ^ (M + 1) := by ring

/-- `2^B 5^j + 1 = 5^M + 2^K` has no solution in the needed range. -/
lemma E5_solve {B K M j : ℕ} (hK : 3 ≤ K) (hM : 3 ≤ M) (hB : B ≤ K + 1) (hj : j < M)
    (E : 2 ^ B * 5 ^ j + 1 = 5 ^ M + 2 ^ K) : False := by
  have hbig := pow5_big M hM
  have h125 : 125 ≤ 5 ^ M := by
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have h8 : 8 ≤ 2 ^ K := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  -- the 2-part
  have h2 : 2 ^ B ≤ 8 * M := by
    rcases le_or_lt B K with hBK | hBK
    · have e1 : 5 ^ M - 1 + 2 ^ K = 2 ^ B * 5 ^ j := by omega
      have h1 : 2 ^ B ∣ 5 ^ M - 1 + 2 ^ K := by rw [e1]; exact dvd_mul_right _ _
      have := two_adic_bound5 (by omega) ((Nat.dvd_add_left (pow_dvd_pow 2 hBK)).mp h1)
      omega
    · have hBe : B = K + 1 := by omega
      subst hBe
      have e1 : 5 ^ M - 1 + 2 ^ K = 2 ^ K * (2 * 5 ^ j) := by
        rw [pow_succ] at E
        have : 2 ^ K * (2 * 5 ^ j) = 2 ^ K * 2 * 5 ^ j := by ring
        omega
      have h1 : 2 ^ K ∣ 5 ^ M - 1 + 2 ^ K := by rw [e1]; exact dvd_mul_right _ _
      have := two_adic_bound5 (by omega) ((Nat.dvd_add_left (dvd_refl _)).mp h1)
      rw [pow_succ]; omega
  rcases j with _ | j
  · -- j = 0
    simp only [pow_zero, mul_one] at E
    have hBK : B = K + 1 := by
      rcases Nat.lt_or_ge B (K + 1) with hc | hc
      · have : 2 ^ B ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · omega
    subst hBK
    rw [pow_succ] at E h2
    nlinarith
  · have hd5 : 5 ^ (j + 1) ∣ 2 ^ K - 1 := by
      have e1 : 2 ^ K - 1 + 5 ^ M = 2 ^ B * 5 ^ (j + 1) := by omega
      have h1 : 5 ^ (j + 1) ∣ 2 ^ K - 1 + 5 ^ M := by rw [e1]; exact dvd_mul_left _ _
      exact (Nat.dvd_add_left (pow_dvd_pow 5 hj.le)).mp h1
    have h5 := five_adic_bound (by omega) (by omega) hd5
    have hprod : 4 * (2 ^ B * 5 ^ (j + 1)) ≤ 40 * (M * K) := by
      calc 4 * (2 ^ B * 5 ^ (j + 1)) = 2 ^ B * (4 * 5 ^ (j + 1)) := by ring
        _ ≤ (8 * M) * (5 * K) := Nat.mul_le_mul h2 h5
        _ = 40 * (M * K) := by ring
    have hKb : 2 ^ K < 10 * (M * K) := by omega
    have hMb : 5 ^ M < 10 * (M * K) := by omega
    have hMK : M ≤ K := by
      refine le_of_not_lt (fun hc => ?_)
      have : M * K ≤ M * M := Nat.mul_le_mul_left M hc.le
      nlinarith
    have hK9 : K ≤ 9 := by
      refine le_of_not_lt (fun hc => ?_)
      have := pow2_big10 K hc
      have : M * K ≤ K * K := Nat.mul_le_mul_right K hMK
      nlinarith
    have hjj : j = 0 := by
      rcases j with _ | j
      · rfl
      · exfalso
        have : 5 ^ 2 ≤ 5 ^ (j + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    subst hjj
    have hBB : B ≤ 6 := by
      refine le_of_not_lt (fun hc => ?_)
      have : 2 ^ 7 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hc
      omega
    have hM9 : M ≤ 9 := by omega
    interval_cases K <;> interval_cases M <;> interval_cases B <;> first | omega | norm_num at E

lemma p5_N8 (a b i j m : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hm : 2 ≤ m)
    (F : (2 : ℤ) ^ (a + 2) * 5 ^ i - 2 ^ (b + 2) * 5 ^ j = 5 ^ m * (8 - 5) - 8 + 1) : False := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hv : (5 : ℤ) ≤ 5 ^ m' := by
    calc (5 : ℤ) = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ m' := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ 5 m'] at F
  generalize (5 : ℤ) ^ m' = v at F hv
  rcases i with _ | i
  · have hw : (1 : ℤ) ≤ 5 ^ j := one_le_pow₀ (by norm_num)
    generalize (5 : ℤ) ^ j = w at F hw
    interval_cases a <;> interval_cases b <;> norm_num at F <;> omega
  · rw [pow_succ 5 i] at F
    have hu : (1 : ℤ) ≤ 5 ^ i := one_le_pow₀ (by norm_num)
    generalize (5 : ℤ) ^ i = u at F hu
    rcases j with _ | j
    · interval_cases a <;> interval_cases b <;> norm_num at F <;> omega
    · rw [pow_succ 5 j] at F
      generalize (5 : ℤ) ^ j = w at F
      interval_cases a <;> interval_cases b <;> norm_num at F <;> omega

lemma p5_core (N X Y : ℤ) (i j m : ℕ) (hN : 16 ≤ N) (hm : 2 ≤ m) (hi : i ≤ m) (hj : j ≤ m)
    (hX0 : 0 < X) (hY0 : 0 < Y) (hX : X = 2 * N ∨ X = N ∨ 2 * X ≤ N) (hY : Y = 2 * N ∨ Y ≤ N)
    (F : X * 5 ^ i - Y * 5 ^ j = 5 ^ m * (N - 5) - N + 1) : X = N ∧ i = m := by
  have hP : (1 : ℤ) ≤ 5 ^ i := one_le_pow₀ (by norm_num)
  have hYp : 0 < Y * 5 ^ j := by positivity
  have hX2 : X ≤ 2 * N := by rcases hX with h | h | h <;> linarith
  obtain ⟨e, rfl⟩ : ∃ e, m = i + e := ⟨m - i, by omega⟩
  rcases e with _ | _ | e
  · -- i = m
    refine ⟨?_, by omega⟩
    simp only [add_zero] at F hj hm ⊢
    have hP25 : (25 : ℤ) ≤ 5 ^ i := by
      calc (25 : ℤ) = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ i := pow_le_pow_right₀ (by norm_num) hm
    rcases hX with h | h | h
    · exfalso
      subst h
      obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
      rw [pow_add] at F hP25
      have hw : (1 : ℤ) ≤ 5 ^ j := one_le_pow₀ (by norm_num)
      rcases d with _ | d
      · simp only [pow_zero, mul_one] at F hP25
        rcases hY with hY | hY
        · subst hY; nlinarith
        · nlinarith
      · have hq : (5 : ℤ) ≤ 5 ^ (d + 1) := by
          calc (5 : ℤ) = 5 ^ 1 := by norm_num
            _ ≤ 5 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hY2 : Y ≤ 2 * N := by rcases hY with h | h <;> linarith
        have h1 := mul_le_mul_of_nonneg_right hY2 (by linarith : (0 : ℤ) ≤ 5 ^ j)
        nlinarith [mul_le_mul_of_nonneg_left hq (by nlinarith : (0 : ℤ) ≤ 5 ^ j * (N + 5))]
    · exact h
    · exfalso; nlinarith
  · -- i = m - 1
    exfalso
    have hP5 : (5 : ℤ) ≤ 5 ^ i := by
      calc (5 : ℤ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add, pow_one] at F
    nlinarith [mul_le_mul_of_nonneg_right hX2 (by linarith : (0 : ℤ) ≤ 5 ^ i)]
  · -- i ≤ m - 2
    exfalso
    rw [pow_add] at F
    have hQ : (25 : ℤ) ≤ 5 ^ (e + 1 + 1) := by
      calc (25 : ℤ) = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ (e + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := mul_le_mul_of_nonneg_right hX2 (by linarith : (0 : ℤ) ≤ 5 ^ i)
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 5 ^ i - 1)
      (by nlinarith : (0 : ℤ) ≤ 5 ^ (e + 1 + 1) * (N - 5) - 2 * N),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 5 ^ (e + 1 + 1) - 25) (by linarith : (0 : ℤ) ≤ N - 5)]

set_option maxHeartbeats 4000000 in
theorem caseC_p5 {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) : ¬ IsHybrid (2 ^ k * 5 ^ m) := by
  have hp : Nat.Prime 5 := Nat.prime_five
  rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp (by norm_num)).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have F : (2 : ℤ) ^ (a + 2) * 5 ^ i - 2 ^ (b + 2) * 5 ^ j
      = 5 ^ m * (2 ^ (k + 1) - 5) - 2 ^ (k + 1) + 1 := by
    rw [pow_add 2 a 2, pow_add 2 b 2]; linear_combination (-1 : ℤ) * E
  rcases eq_or_lt_of_le hk with hk2 | hk3
  · subst hk2
    exact p5_N8 a b i j m ha hb hm (by norm_num at F ⊢; linarith)
  have hN16 : (16 : ℤ) ≤ 2 ^ (k + 1) := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (k + 1) ∨ (2 : ℤ) ^ (a + 2) = 2 ^ (k + 1) ∨
      2 * 2 ^ (a + 2) ≤ (2 : ℤ) ^ (k + 1) := by
    rcases (by omega : a = k ∨ a + 1 = k ∨ a + 2 ≤ k) with h | h | h
    · left; subst h; ring
    · right; left; rw [← h]
    · right; right
      calc 2 * (2 : ℤ) ^ (a + 2) = 2 ^ (a + 3) := by ring
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY : (2 : ℤ) ^ (b + 2) = 2 * 2 ^ (k + 1) ∨ (2 : ℤ) ^ (b + 2) ≤ 2 ^ (k + 1) := by
    rcases (by omega : b = k ∨ b + 1 ≤ k) with h | h
    · left; subst h; ring
    · right; exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hXN, rfl⟩ := p5_core _ _ _ i j m hN16 hm hi hj (by positivity) (by positivity) hX hY F
  rw [hXN] at F
  have E5 : 2 ^ (b + 2) * 5 ^ j + 1 = 5 ^ (i + 1) + 2 ^ (k + 1) := by
    have : (2 : ℤ) ^ (b + 2) * 5 ^ j + 1 = 5 ^ (i + 1) + 2 ^ (k + 1) := by
      rw [pow_succ 5 i]; linear_combination (-1 : ℤ) * F
    exact_mod_cast this
  exact E5_solve (by omega) (by omega) (by omega) (by omega) E5

/-- Complete answer for `p = 5`: `2^k 5^m` (`k ≥ 1`, `m ≥ 2`) is never hybrid. -/
theorem p5_complete {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) : ¬ IsHybrid (2 ^ k * 5 ^ m) := by
  rcases eq_or_lt_of_le hk with h1 | h2
  · subst h1
    exact caseA Nat.prime_five (by norm_num) le_rfl hm (by norm_num)
  · exact caseC_p5 (by omega) hm

/-! ## Every odd prime `p`, `N = 2^(k+1)` large: `2^(k+1) ≥ p^(2m+1)` gives no hybrid numbers -/

set_option maxHeartbeats 4000000 in
lemma big_i (p N A B : ℤ) (i j m : ℕ) (hp : 3 ≤ p) (hN : 2 * p + 2 ≤ N) (hA : 0 < A)
    (h2A : 2 * A ≤ N) (hB : 0 < B) (hi : i ≤ m)
    (F : (p - 1) * (A * p ^ i - B * p ^ j) = p ^ m * (N - p) - N + 1) : i = m := by
  refine le_antisymm hi (le_of_not_lt (fun hlt => ?_))
  obtain ⟨e, rfl⟩ : ∃ e, m = i + (e + 1) := ⟨m - i - 1, by omega⟩
  rw [pow_add] at F
  have hPi : (1 : ℤ) ≤ p ^ i := one_le_pow₀ (by linarith)
  have hPe : p ≤ p ^ (e + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hBj : 0 < B * p ^ j := by positivity
  have h1 : 2 * ((p - 1) * (A * p ^ i)) ≤ (p - 1) * N * p ^ i := by
    have := mul_le_mul_of_nonneg_left h2A (by nlinarith : (0 : ℤ) ≤ (p - 1) * p ^ i)
    nlinarith
  have h2 : p ^ i * p * (N - p) ≤ p ^ i * p ^ (e + 1) * (N - p) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hPe (by linarith)
  have h3 : 0 ≤ (p ^ i - 1) * (N * (p + 1) - 2 * p ^ 2) := by
    apply mul_nonneg (by linarith); nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℤ) < p - 1) hBj]

set_option maxHeartbeats 4000000 in
lemma big_core (p A B G Pj : ℤ) (m : ℕ) (hp : 3 ≤ p) (hpodd : p % 2 = 1) (hm : 2 ≤ m)
    (hA0 : 1 ≤ A) (hApar : A = 1 ∨ A % 2 = 0) (hG2 : 2 ≤ G) (hGe : G % 2 = 0)
    (hB0 : 1 ≤ B) (hdiv : B ∣ A ∨ A ∣ B) (hPj0 : 1 ≤ Pj) (hPj : Pj ≤ p ^ m)
    (hN : p ^ (2 * m + 1) ≤ G * A)
    (H0 : (p - 1) * (B * Pj) = (p - A * (G + 1 - p)) * p ^ m + G * A - 1) : False := by
  obtain ⟨S, hS⟩ : (p - 1) ∣ p ^ m - 1 := by simpa using sub_dvd_pow_sub_pow p 1 m
  have hp1 : (0 : ℤ) < p - 1 := by linarith
  have hpm : p ^ 2 ≤ p ^ m := pow_le_pow_right₀ (by linarith) hm
  have hS1 : p + 1 ≤ S := by nlinarith
  have hBP : 1 ≤ B * Pj := by nlinarith
  have hbig : p ^ (2 * m + 1) = p ^ m * p ^ m * p := by ring
  rcases lt_trichotomy (p - A * (G + 1 - p)) 0 with hc | hc | hc
  · -- c < 0
    have hu : 1 ≤ G + 1 - p := by
      refine le_of_not_lt (fun h => ?_)
      have : A * (G + 1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hu2 : 2 ≤ G + 1 - p := by omega
    -- B Pj = A + 1 - t S with t = A u - p
    have K : B * Pj = A + 1 - (A * (G + 1 - p) - p) * S := by
      apply mul_left_cancel₀ (ne_of_gt hp1)
      linear_combination H0 + (p - A * (G + 1 - p)) * hS
    have ht : 1 ≤ A * (G + 1 - p) - p := by linarith
    have hAtS : (A * (G + 1 - p) - p) * S ≤ A := by linarith
    have hAS : S ≤ A := by nlinarith
    have ht2 : 2 * A - p ≤ A * (G + 1 - p) - p := by nlinarith
    have h4 : (2 * A - p) * S ≤ A := by
      rcases le_or_lt (2 * A - p) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right ht2 (by linarith : (0 : ℤ) ≤ S)]
    nlinarith
  · -- c = 0
    rcases hApar with h | h
    · subst h; omega
    · have : (A * (G + 1 - p)) % 2 = 0 := by rw [Int.mul_emod, h]; simp
      omega
  · rcases le_or_lt (G + 1 - p) 0 with hu | hu
    · -- u ≤ 0
      have K : B * Pj = p * S + 1 + A * ((p - 1 - G) * S + 1) := by
        apply mul_left_cancel₀ (ne_of_gt hp1)
        linear_combination H0 + (p + A * (p - 1 - G)) * hS
      have hw : 0 ≤ (p - 1 - G) * S := mul_nonneg (by linarith) (by linarith)
      have hpS : 0 < p * S + 1 := by nlinarith
      have hGp : G * A ≤ (p - 1) * A := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hR : (p - 1) * (p * S + 1) = p ^ m * p - 1 := by linear_combination (-p) * hS
      have hpm1 : (1 : ℤ) ≤ p ^ m := one_le_pow₀ (by linarith)
      rcases hdiv with h | h
      · have hd : B ∣ p * S + 1 := by
          have : p * S + 1 = B * Pj - A * ((p - 1 - G) * S + 1) := by linarith
          rw [this]; exact dvd_sub (dvd_mul_right B Pj) (dvd_mul_of_dvd_left h _)
        have hBle := Int.le_of_dvd hpS hd
        have hAle : A ≤ A * ((p - 1 - G) * S + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
        have hAlt : A < B * Pj := by linarith
        have h5 : B * Pj ≤ (p * S + 1) * p ^ m := by
          calc B * Pj ≤ (p * S + 1) * Pj := mul_le_mul_of_nonneg_right hBle (by linarith)
            _ ≤ (p * S + 1) * p ^ m := mul_le_mul_of_nonneg_left hPj (by linarith)
        have h6 : (p - 1) * A < (p - 1) * ((p * S + 1) * p ^ m) :=
          mul_lt_mul_of_pos_left (by linarith) hp1
        have h7 : (p - 1) * ((p * S + 1) * p ^ m) = p ^ m * p ^ m * p - p ^ m := by
          linear_combination (-p * p ^ m) * hS
        linarith
      · have hd : A ∣ p * S + 1 := by
          have : p * S + 1 = B * Pj - A * ((p - 1 - G) * S + 1) := by linarith
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_right A _)
        have hAle := Int.le_of_dvd hpS hd
        have h6 : (p - 1) * A ≤ (p - 1) * (p * S + 1) := mul_le_mul_of_nonneg_left hAle hp1.le
        have h9 : 0 ≤ p ^ m * (p ^ m - 1) * p :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        nlinarith
    · -- u ≥ 2
      have hu2 : 2 ≤ G + 1 - p := by omega
      have hAu : A * (G + 1 - p) ≤ p - 1 := by linarith
      have hAp : 2 * A ≤ p - 1 := by nlinarith
      have hN2 : G * A = A * (G + 1 - p) + (p - 1) * A := by ring
      have hp2 : p ^ 2 ≤ p ^ (2 * m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have h10 : (p - 1) * (2 * A) ≤ (p - 1) * (p - 1) := mul_le_mul_of_nonneg_left hAp hp1.le
      have h11 : 2 * (G * A) ≤ 2 * (p - 1) + (p - 1) * (p - 1) := by
        rw [hN2]; nlinarith
      nlinarith

set_option maxHeartbeats 4000000 in
/-- For every odd prime `p` and every `m ≥ 2`: if `2^(k+1) ≥ p^(2m+1)`, then `2^k p^m`
is not hybrid. -/
theorem caseBig {p k m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hm : 2 ≤ m)
    (hNbig : p ^ (2 * m + 1) ≤ 2 ^ (k + 1)) : ¬ IsHybrid (2 ^ k * p ^ m) := by
  rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have hp3 : (3 : ℤ) ≤ p := by
    have := hp.two_le; have : (3 : ℕ) ≤ p := by omega
    exact_mod_cast this
  have hpodd : (p : ℤ) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    omega
  have hNb : (p : ℤ) ^ (2 * m + 1) ≤ 2 ^ (k + 1) := by exact_mod_cast hNbig
  have hN : (2 : ℤ) ^ (k + 1) = 2 ^ (k + 1 - a) * 2 ^ a := by
    rw [← pow_add]; congr 1; omega
  have F : ((p : ℤ) - 1) * (2 ^ a * p ^ i - 2 ^ b * p ^ j)
      = p ^ m * (2 ^ (k + 1) - p) - 2 ^ (k + 1) + 1 := by
    linear_combination (-1 : ℤ) * E
  have h2A : 2 * (2 : ℤ) ^ a ≤ 2 ^ (k + 1) := by
    rw [pow_succ]; have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ha; linarith
  have hNp : 2 * (p : ℤ) + 2 ≤ 2 ^ (k + 1) := by
    have h1 : (p : ℤ) ^ 2 ≤ p ^ (2 * m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have him := big_i (p : ℤ) _ _ _ i j m hp3 hNp (by positivity) h2A (by positivity) hi F
  subst him
  have hG2 : (2 : ℤ) ≤ 2 ^ (k + 1 - a) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1 - a) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGe : (2 : ℤ) ^ (k + 1 - a) % 2 = 0 := by
    rw [show k + 1 - a = (k - a) + 1 by omega, pow_succ]; simp
  have hApar : (2 : ℤ) ^ a = 1 ∨ (2 : ℤ) ^ a % 2 = 0 := by
    rcases a with _ | a
    · left; simp
    · right; rw [pow_succ]; simp
  have hdiv : (2 : ℤ) ^ b ∣ 2 ^ a ∨ (2 : ℤ) ^ a ∣ 2 ^ b := by
    rcases le_total a b with h | h
    · right; exact pow_dvd_pow 2 h
    · left; exact pow_dvd_pow 2 h
  have hPj : (p : ℤ) ^ j ≤ p ^ i := pow_le_pow_right₀ (by linarith) hj
  apply big_core (p : ℤ) (2 ^ a) (2 ^ b) (2 ^ (k + 1 - a)) (p ^ j) i hp3 hpodd hm
    (one_le_pow₀ (by norm_num)) hApar hG2 hGe (one_le_pow₀ (by norm_num)) hdiv
    (one_le_pow₀ (by linarith)) hPj (by rw [← hN]; exact hNb)
  rw [hN] at F
  linear_combination (-1 : ℤ) * F

/-! ## The last case: `p ≥ 5`, `m ≥ 4`, `p + 3 ≤ 2^(k+1)`, every prime at once -/

lemma gc_q2 (p x q : ℤ) (hp : 0 < p) (h : x = p * q) (h1 : p < x) (h2 : x < 3 * p) : q = 2 := by
  have h3 : 1 < q := by nlinarith
  have h4 : q < 3 := by nlinarith
  omega

lemma gc_q1 (p x q : ℤ) (hp : 0 < p) (h : x = p * q) (h1 : p < x) (h2 : x < 2 * p) : False := by
  have h3 : 1 < q := by nlinarith
  nlinarith

lemma gc_zero (p x q : ℤ) (hp : 0 < p) (h : x = p * q) (h0 : 0 ≤ x) (h1 : x < p) : x = 0 := by
  have h3 : 0 ≤ q := by nlinarith
  have h4 : q < 1 := by nlinarith
  have h5 : q = 0 := by omega
  rw [h, h5, mul_zero]

lemma gc_geom_parity (p : ℤ) (hp : p % 2 = 1) (m : ℕ) :
    (∑ t ∈ Finset.range m, p ^ t) % 2 = (m : ℤ) % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : p ^ m % 2 = 1 := Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr hp))
    push_cast
    omega

lemma gc_cube_le (x : ℕ) : x ^ 3 ≤ 16 ^ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · norm_num
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h2 : x + 1 ≤ 2 * x := by omega
    calc (x + 1) ^ 3 ≤ (2 * x) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = 8 * x ^ 3 := by ring
      _ ≤ 16 * 16 ^ x := by omega
      _ = 16 ^ (x + 1) := by ring

lemma gc_five_pow (r : ℕ) (hr : 1 ≤ r) : 2 * r + 2 ≤ 5 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma gc_five_pow2 (t : ℕ) (ht : 1 ≤ t) : (t + 5) ^ 2 ≤ 8 * 5 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    calc (t + 1 + 5) ^ 2 ≤ 5 * (t + 5) ^ 2 := by nlinarith
      _ ≤ 5 * (8 * 5 ^ t) := by omega
      _ = 8 * 5 ^ (t + 1) := by ring

/-- 2-adic size of `R = (p^(m+1) - 1)/(p - 1)` for odd `m`. -/
lemma gc_R_two_adic {p m e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : Odd m) (R : ℤ) (hR0 : 0 < R)
    (hR : R * ((p : ℤ) - 1) = (p : ℤ) ^ (m + 1) - 1) (hd : (2 : ℤ) ^ e ∣ R) :
    e + 1 ≤ padicValNat 2 (p + 1) + padicValNat 2 (m + 1) := by
  obtain ⟨R', rfl⟩ := Int.eq_ofNat_of_zero_le hR0.le
  have h1 : 1 ≤ p := by omega
  have h2 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  have hRn : R' * (p - 1) = p ^ (m + 1) - 1 := by
    zify [h1, h2]; linarith [hR]
  have hd' : 2 ^ e ∣ R' := by
    have : ((2 ^ e : ℕ) : ℤ) ∣ (R' : ℤ) := by exact_mod_cast hd
    exact Int.natCast_dvd_natCast.mp this
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have hev : Even (m + 1) := by obtain ⟨t, ht⟩ := hm; exact ⟨t + 1, by omega⟩
  have key := padicValNat.pow_two_sub_pow (x := p) (y := 1) (by omega)
    (by omega) hpodd (n := m + 1) (by omega) hev
  rw [one_pow] at key
  have hne : p ^ (m + 1) - 1 ≠ 0 := by
    have : 3 ≤ p ^ (m + 1) := le_trans hp3 (Nat.le_self_pow (by omega) p)
    omega
  have hdvd : 2 ^ (e + padicValNat 2 (p - 1)) ∣ p ^ (m + 1) - 1 := by
    rw [pow_add, ← hRn]
    exact mul_dvd_mul hd' pow_padicValNat_dvd
  have := (padicValNat_dvd_iff_le hne).1 hdvd
  omega

/-- `2^v ≤ n` when `v = v₂(n)`. -/
lemma gc_pow_val_le (n : ℕ) (hn : n ≠ 0) : 2 ^ padicValNat 2 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

/-- The order of `2` modulo `p = 2^s + 1`, and LTE at `p`. -/
lemma gc_order {p s K j : ℕ} (hp : p.Prime) (hps : p = 2 ^ s + 1) (hs : 2 ≤ s) (hj : 1 ≤ j)
    (hK : 1 ≤ K) (h : p ^ j ∣ 2 ^ K - 1) : ∃ x, K = 2 * s * x ∧ 1 ≤ x ∧ p ^ j ≤ p * x := by
  haveI := Fact.mk hp
  have h4s : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hp5 : 5 ≤ p := by omega
  have hp1 : p ∣ 2 ^ K - 1 := dvd_trans (dvd_pow_self p (by omega)) h
  have hsq : 2 ^ (2 * s) = p * (p - 2) + 1 := by
    rw [show 2 * s = s + s by ring, pow_add]
    have : 2 ^ s = p - 1 := by omega
    rw [this]
    zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
    ring
  have h2s : 2 ^ (2 * s) % p = 1 := by
    rw [hsq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hKp : 2 ^ K % p = 1 := by
    obtain ⟨t, ht⟩ := hp1
    have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have : 2 ^ K = p * t + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨q, r, hr, hKqr⟩ : ∃ q r, r < 2 * s ∧ K = 2 * s * q + r :=
    ⟨K / (2 * s), K % (2 * s), Nat.mod_lt _ (by omega), (Nat.div_add_mod K (2 * s)).symm⟩
  have hrp : 2 ^ r % p = 1 := by
    rw [hKqr, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h2s] at hKp
    simpa using hKp
  have hr0 : r = 0 := by
    rcases lt_trichotomy r s with hrs | hrs | hrs
    · have hlt : 2 ^ r < p := by
        have : 2 ^ r < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) hrs
        omega
      rw [Nat.mod_eq_of_lt hlt] at hrp
      rcases r with _ | r
      · rfl
      · rw [pow_succ] at hrp; omega
    · subst hrs
      rw [Nat.mod_eq_of_lt (by omega)] at hrp
      omega
    · exfalso
      obtain ⟨d, rfl⟩ : ∃ d, r = s + d := ⟨r - s, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have hds : d < s := by omega
      have ht2 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
      have hts : 2 * 2 ^ d ≤ 2 ^ s := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdecomp : 2 ^ (s + d) = (p - 2 ^ d) + p * (2 ^ d - 1) := by
        rw [pow_add]
        have : 2 ^ s = p - 1 := by omega
        rw [this]
        zify [show 2 ^ d ≤ p by omega, show 1 ≤ 2 ^ d by omega, show 1 ≤ p by omega]
        ring
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hrp
      omega
  subst hr0
  simp only [add_zero] at hKqr
  subst hKqr
  have hq : 1 ≤ q := by
    rcases q with _ | q
    · simp at hK
    · omega
  refine ⟨q, rfl, hq, ?_⟩
  have hx1 : 1 < 2 ^ (2 * s) := Nat.one_lt_two_pow (by omega)
  have hpd : p ∣ 2 ^ (2 * s) - 1 := ⟨p - 2, by omega⟩
  have hpn : ¬ p ∣ 2 ^ (2 * s) := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)
    omega
  have key := padicValNat.pow_sub_pow (p := p) (hp.odd_of_ne_two (by omega)) (x := 2 ^ (2 * s))
    (y := 1) hx1 hpd hpn (n := q) (by omega)
  have hv1 : padicValNat p (2 ^ (2 * s) - 1) = 1 := by
    rw [show 2 ^ (2 * s) - 1 = p * (p - 2) by omega, padicValNat.mul (by omega) (by omega),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [hv1, one_pow, ← pow_mul] at key
  have hne : 2 ^ (2 * s * q) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (2 * s * q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * s * q) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hjv := (padicValNat_dvd_iff_le hne).1 h
  have hv : p ^ padicValNat p q ≤ q := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  calc p ^ j ≤ p ^ (1 + padicValNat p q) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = p * p ^ padicValNat p q := by ring
    _ ≤ p * q := Nat.mul_le_mul_left p hv

set_option maxHeartbeats 4000000 in
/-- Step 1 when `N < 2p`. -/
lemma gc_step1_small (p N A B : ℤ) (i j m : ℕ) (hp5 : 5 ≤ p) (hpodd : p % 2 = 1) (hm : 4 ≤ m)
    (hpN : p + 3 ≤ N) (hN2p : N < 2 * p) (hA : 1 ≤ A) (h2A : 2 * A ≤ N) (hB : 1 ≤ B)
    (h2B : 2 * B ≤ N) (hBpar : B = 1 ∨ B % 2 = 0) (hN4 : N % 4 = 0) (hi : i ≤ m)
    (F : (p - 1) * (A * p ^ i - B * p ^ j) = p ^ m * (N - p) - N + 1) : i = m := by
  refine le_antisymm hi (le_of_not_lt (fun hlt => ?_))
  have hp0 : (0 : ℤ) < p := by linarith
  have hBj : 1 ≤ B * p ^ j := by
    have : (1 : ℤ) ≤ p ^ j := one_le_pow₀ (by linarith)
    nlinarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hpm : p ^ 2 ≤ p ^ m' := pow_le_pow_right₀ (by linarith) (by omega)
  rcases i with _ | i
  · -- i = 0
    simp only [pow_zero, mul_one] at F
    have h1 : (p - 1) * (A - B * p ^ j) ≤ (p - 1) * (A - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (p - 1) * (A - 1) ≤ (p - 1) * p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : 3 * p ^ (m' + 1) ≤ p ^ (m' + 1) * (N - p) := by
      have : (0 : ℤ) ≤ p ^ (m' + 1) := by positivity
      nlinarith
    rw [pow_succ] at h3 F
    have hX : p ^ 2 * p ≤ p ^ m' * p := mul_le_mul_of_nonneg_right hpm (by linarith)
    have hY : p ^ 2 ≤ p ^ 2 * p := le_mul_of_one_le_right (by positivity) (by linarith)
    have hZ : p ≤ p ^ 2 := by nlinarith
    linarith
  · rcases j with _ | j
    · -- j = 0
      simp only [pow_zero, mul_one] at F
      have hx : B + N - 1 = p * (p ^ m' * (N - p) - (p - 1) * A * p ^ i + B) := by
        rw [pow_succ] at F; linear_combination F
      have hq := gc_q2 p _ _ hp0 hx (by linarith) (by linarith)
      rw [hq] at hx
      rcases hBpar with hB1 | hB2
      · rw [hB1] at hx; omega
      · omega
    · -- j ≥ 1
      have hx : N - 1 = p * (p ^ m' * (N - p) - (p - 1) * (A * p ^ i - B * p ^ j)) := by
        rw [pow_succ, pow_succ, pow_succ] at F; linear_combination F
      exact gc_q1 p _ _ hp0 hx (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
/-- Steps 2 and 3: `u ≥ 2` is impossible; normal form `(3)`. -/
lemma gc_reduce (p A B G Pj S : ℤ) (m : ℕ) (hp5 : 5 ≤ p) (hpodd : p % 2 = 1) (hm : 4 ≤ m)
    (hA0 : 1 ≤ A) (hApar : A = 1 ∨ A % 2 = 0) (hG2 : 2 ≤ G) (hGe : G % 2 = 0)
    (hB0 : 1 ≤ B) (h2B : 2 * B ≤ G * A) (hPj0 : 1 ≤ Pj) (hPjp : Pj = 1 ∨ ∃ Q, Pj = p * Q)
    (hpN : p + 3 ≤ G * A) (hS : (p - 1) * S = p ^ m - 1)
    (H0 : (p - 1) * (B * Pj) = (p - A * (G + 1 - p)) * p ^ m + G * A - 1) :
    G ≤ p - 1 ∧ B * Pj = p * S + 1 + A * ((p - 1 - G) * S + 1) := by
  have hp1 : (0 : ℤ) < p - 1 := by linarith
  have hpm : p ^ 4 ≤ p ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 * p ^ 3 ≤ p ^ 4 := by
    have e : p ^ 4 = p ^ 3 * p := by ring
    rw [e]; nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ p ^ 3) (by linarith : (0 : ℤ) ≤ p - 4)]
  have hp30 : (0 : ℤ) ≤ p ^ 3 := by positivity
  have hp20 : (25 : ℤ) ≤ p ^ 2 := by nlinarith
  have h5 : 0 < (p - 1) * (S - p ^ 2) := by
    have : (p - 1) * (S - p ^ 2) = (p - 1) * S - p ^ 3 + p ^ 2 := by ring
    rw [this]; linarith
  have hS2 : p ^ 2 < S := by
    refine lt_of_not_le (fun hc => ?_)
    have : (p - 1) * (S - p ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hS0 : 0 ≤ S := by linarith
  have hBP : 1 ≤ B * Pj := by nlinarith
  have K : B * Pj = A + 1 + (p - A * (G + 1 - p)) * S := by
    apply mul_left_cancel₀ (ne_of_gt hp1)
    linear_combination H0 - (p - A * (G + 1 - p)) * hS
  rcases lt_trichotomy (p - A * (G + 1 - p)) 0 with hc | hc | hc
  · exfalso
    have hu : 1 ≤ G + 1 - p := by
      refine le_of_not_lt (fun h => ?_)
      have : A * (G + 1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hu2 : 2 ≤ G + 1 - p := by omega
    have ht : 1 ≤ A * (G + 1 - p) - p := by linarith
    have hAtS : (A * (G + 1 - p) - p) * S ≤ A := by linarith
    have hAS : S ≤ A := by
      have := mul_le_mul_of_nonneg_right ht hS0
      linarith
    have hAp : p + 1 ≤ A := by nlinarith
    have ht2 : 2 * A - p ≤ A * (G + 1 - p) - p := by
      have := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℤ) ≤ A)
      linarith
    have h6 : A + 1 ≤ A * (G + 1 - p) - p := by linarith
    have h7 : (A + 1) * S ≤ (A * (G + 1 - p) - p) * S := mul_le_mul_of_nonneg_right h6 hS0
    have h8 : A + 1 ≤ (A + 1) * S := le_mul_of_one_le_right (by linarith) (by nlinarith)
    linarith
  · exfalso
    rcases hApar with h | h
    · subst h; omega
    · have : (A * (G + 1 - p)) % 2 = 0 := by rw [Int.mul_emod, h]; simp
      omega
  · rcases le_or_lt (G + 1 - p) 0 with hu | hu
    · refine ⟨by linarith, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hp1)
      linear_combination H0 - (p + A * (p - 1 - G)) * hS
    · exfalso
      have hu2 : 2 ≤ G + 1 - p := by omega
      have hAu : A * (G + 1 - p) ≤ p - 1 := by linarith
      have hAp : 2 * A ≤ p - 1 := by nlinarith
      have hN2 : G * A = A * (G + 1 - p) + (p - 1) * A := by ring
      have hNp : G * A < p ^ 2 := by nlinarith
      rcases hPjp with hP | ⟨Q, hQ⟩
      · rw [hP] at K
        have : S < B := by nlinarith
        nlinarith
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hT : S = 1 + p * (S - p ^ m') := by
          rw [pow_succ] at hS; linear_combination (-1 : ℤ) * hS
        have hx : A * (G + 1 - p - 1) - 1
            = p * (1 + (p - A * (G + 1 - p)) * (S - p ^ m') - B * Q) := by
          rw [hQ] at K
          linear_combination (p - A * (G + 1 - p)) * hT + K
        have hAu2 : 0 ≤ A * (G + 1 - p - 2) := mul_nonneg (by linarith) (by linarith)
        have hx0 := gc_zero p _ _ (by linarith) hx (by linarith) (by linarith)
        have hA1 : A = 1 := by linarith
        subst hA1
        have : G = p + 1 := by linarith
        linarith

set_option maxHeartbeats 4000000 in
/-- Step 4, `m` odd: `A ∣ B`. -/
lemma gc_step4_odd (p A B G Pj S : ℤ) (m : ℕ) (hp5 : 5 ≤ p) (hm : 5 ≤ m)
    (hA0 : 1 ≤ A) (hB0 : 1 ≤ B) (hGle : G ≤ p - 1) (h2B : 2 * B ≤ G * A)
    (hPj0 : 1 ≤ Pj) (hPjN : Pj ≤ G * A - 1) (hS : (p - 1) * S = p ^ m - 1)
    (hAb : 2 * A ≤ (p + 1) * ((m : ℤ) + 1)) (hpow : ((m : ℤ) + 1) ^ 2 ≤ 8 * p ^ (m - 4))
    (K3 : B * Pj = p * S + 1 + A * ((p - 1 - G) * S + 1)) : False := by
  have hp1 : (0 : ℤ) < p - 1 := by linarith
  have hpm4 : p ^ m = p ^ 4 * p ^ (m - 4) := by rw [← pow_add]; congr 1; omega
  have hS0 : 0 ≤ S := by
    have : (1 : ℤ) ≤ p ^ m := one_le_pow₀ (by linarith)
    nlinarith
  have hw : 0 ≤ (p - 1 - G) * S := mul_nonneg (by linarith) hS0
  have hR : (p - 1) * (p * S + 1) = p ^ m * p - 1 := by linear_combination p * hS
  have hRm : p ^ m < p * S + 1 := by
    have : (1 : ℤ) < p ^ m := one_lt_pow₀ (by linarith) (by omega)
    nlinarith
  have hBP : p ^ m < B * Pj := by nlinarith
  have hGA : G * A ≤ (p - 1) * A := mul_le_mul_of_nonneg_right hGle (by linarith)
  have hN2 : 2 * (G * A) ≤ (p - 1) * ((p + 1) * ((m : ℤ) + 1)) := by nlinarith
  have hBPN : 2 * (B * Pj) ≤ (G * A) * (G * A - 1) := by
    have := mul_le_mul h2B hPjN (by linarith) (by nlinarith)
    nlinarith
  have hsq : 2 * p ^ m < (G * A) ^ 2 := by nlinarith
  have hsq2 : 4 * (G * A) ^ 2 ≤ ((p - 1) * ((p + 1) * ((m : ℤ) + 1))) ^ 2 := by
    have h0 : 0 ≤ 2 * (G * A) := by nlinarith
    nlinarith
  have hpm0 : (0 : ℤ) < p ^ (m - 4) := by positivity
  have hp40 : (0 : ℤ) < p ^ 4 := by positivity
  have hkey : ((p - 1) * ((p + 1) * ((m : ℤ) + 1))) ^ 2 < p ^ 4 * ((m : ℤ) + 1) ^ 2 := by
    have : ((p - 1) * ((p + 1) * ((m : ℤ) + 1))) ^ 2 = (p ^ 2 - 1) ^ 2 * ((m : ℤ) + 1) ^ 2 := by ring
    rw [this]
    have hm1 : (0 : ℤ) < ((m : ℤ) + 1) ^ 2 := by positivity
    have : (p ^ 2 - 1) ^ 2 < p ^ 4 := by nlinarith
    nlinarith
  have h8 : p ^ 4 * ((m : ℤ) + 1) ^ 2 ≤ 8 * p ^ m := by
    rw [hpm4]; nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Step 5a: `B ∣ A`, `B < A`, `w ≥ 2`. -/
lemma gc_step5a (p A B E G S : ℤ) (j m : ℕ) (hp5 : 5 ≤ p) (hm : 4 ≤ m) (hj : j ≤ m)
    (hB0 : 1 ≤ B) (hE : 2 ≤ E) (hAE : A = E * B) (hw : 2 ≤ p - 1 - G)
    (hS : (p - 1) * S = p ^ m - 1)
    (K3 : B * p ^ j = p * S + 1 + A * ((p - 1 - G) * S + 1)) : False := by
  have hp1 : (0 : ℤ) < p - 1 := by linarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hpm' : p ^ 2 ≤ p ^ m' := pow_le_pow_right₀ (by linarith) (by omega)
  have hSm : p ^ m' < S := by
    rw [pow_succ] at hS
    have : (1 : ℤ) ≤ p ^ m' := one_le_pow₀ (by linarith)
    nlinarith
  have hS0 : 0 < S := by nlinarith
  have hA2 : 2 * B ≤ A := by rw [hAE]; nlinarith
  have hbig : 4 * B * S < B * p ^ j := by
    have h1 : 2 * S ≤ (p - 1 - G) * S := mul_le_mul_of_nonneg_right hw hS0.le
    have h2 : 2 * B * (2 * S) ≤ A * ((p - 1 - G) * S) := mul_le_mul hA2 h1 (by linarith) (by linarith)
    nlinarith
  have hpj : 4 * S < p ^ j := by nlinarith
  have hjm : j = m' + 1 := by
    refine le_antisymm hj (le_of_not_lt (fun h => ?_))
    have : p ^ j ≤ p ^ m' := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  subst hjm
  -- (4): (B h - p) S = A - B + 1
  have h4 : (B * (p - 1 - E * (p - 1 - G)) - p) * S = A - B + 1 := by
    rw [hAE] at K3 ⊢
    linear_combination B * hS + K3
  have hRHS : 0 < A - B + 1 := by linarith
  have hBh : 1 ≤ B * (p - 1 - E * (p - 1 - G)) - p := by
    refine le_of_not_lt (fun hc => ?_)
    have : (B * (p - 1 - E * (p - 1 - G)) - p) * S ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0.le
    linarith
  have hh : 1 ≤ p - 1 - E * (p - 1 - G) := by nlinarith
  have hEw : 2 * E ≤ E * (p - 1 - G) := by nlinarith
  have hE2 : 2 * E ≤ p - 2 := by linarith
  have hA2p : 2 * (A - B + 1) < B * p := by rw [hAE]; nlinarith
  have hSA : S ≤ A - B + 1 := by nlinarith
  have hB2p : 2 * p < B := by nlinarith
  have hBh2 : B < 2 * (B * (p - 1 - E * (p - 1 - G)) - p) := by nlinarith
  have : B * S < B * p := by nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Step 5b, `m` odd: `w = 0`, `G = p - 1`. -/
lemma gc_step5b (p A B Pj S x : ℤ) (m r : ℕ) (hp5 : 5 ≤ p) (hmr : m = 2 * r + 1) (hr : 2 ≤ r)
    (hA0 : 1 ≤ A) (hB0 : 1 ≤ B) (hPj0 : 1 ≤ Pj) (hBm : B ≤ (m : ℤ) + 1) (hPjx : Pj ≤ p * x)
    (hpr : (m : ℤ) + 1 ≤ p ^ r) (hpr2 : p ^ 2 ≤ p ^ r) (hx3 : x ^ 3 ≤ (p - 1) * A)
    (hS : (p - 1) * S = p ^ m - 1)
    (K3 : B * Pj = p * S + 1 + A * ((p - 1 - (p - 1)) * S + 1)) : False := by
  have hp1 : (0 : ℤ) < p - 1 := by linarith
  have hS0 : 0 ≤ S := by
    have : (1 : ℤ) ≤ p ^ m := one_le_pow₀ (by linarith)
    nlinarith
  have hRm : p ^ m < p * S + 1 := by
    have : (1 : ℤ) < p ^ m := one_lt_pow₀ (by linarith) (by omega)
    nlinarith
  have hpm : p ^ m = p * (p ^ r * p ^ r) := by rw [hmr]; ring
  have hK : B * Pj = p * S + 1 + A := by linear_combination K3
  have hBP : p ^ m < B * Pj := by linarith
  have hx0 : 0 < x := by
    refine lt_of_not_le (fun hc => ?_)
    have : p * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hup : B * Pj ≤ ((m : ℤ) + 1) * (p * x) :=
    mul_le_mul hBm hPjx (by linarith) (by linarith)
  have hpr0 : (0 : ℤ) < p ^ r := by positivity
  have h1 : p * (p ^ r * p ^ r) < p ^ r * (p * x) := by
    have := mul_le_mul_of_nonneg_right hpr (by nlinarith : (0 : ℤ) ≤ p * x)
    nlinarith
  have hxr : p ^ r < x := by
    refine lt_of_not_le (fun hc => ?_)
    have : p ^ r * p * (x - p ^ r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  have hxp : p ^ 2 < x := by linarith
  have hxm : (m : ℤ) + 1 < x := by linarith
  have hpS : 0 ≤ p * S := mul_nonneg (by linarith) hS0
  have hAlt : A < B * Pj := by linarith
  have h2 : (p - 1) * A < (p - 1) * (((m : ℤ) + 1) * (p * x)) :=
    mul_lt_mul_of_pos_left (by linarith) hp1
  have h3 : (p - 1) * (((m : ℤ) + 1) * (p * x)) < p ^ 2 * ((m : ℤ) + 1) * x := by nlinarith
  have h4 : p ^ 2 * ((m : ℤ) + 1) * x < x * x * x := by
    have : p ^ 2 * ((m : ℤ) + 1) < x * x := by nlinarith
    nlinarith
  nlinarith

set_option maxHeartbeats 8000000 in
/-- The last case: every prime `p ≥ 5`, `m ≥ 4`, `p + 3 ≤ 2^(k+1)`. -/
theorem caseC_general {p k m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : 1 ≤ k) (hm : 4 ≤ m)
    (hN : p + 3 ≤ 2 ^ (k + 1)) : ¬ IsHybrid (2 ^ k * p ^ m) := by
  have hodd : p ≠ 2 := by omega
  rintro ⟨d₁, d₂, h₁, h₂, -, hσ⟩
  have E := (key_iff (d₁ := d₁) (d₂ := d₂) hp hodd).1 hσ
  obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form hp h₁
  obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form hp h₂
  push_cast at E
  have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast h5
  have hpodd : (p : ℤ) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    omega
  have hpNz : (p : ℤ) + 3 ≤ 2 ^ (k + 1) := by exact_mod_cast hN
  have hN4 : (2 : ℤ) ^ (k + 1) % 4 = 0 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show k' + 1 + 1 = k' + 2 by omega, pow_add]; norm_num
  have F : ((p : ℤ) - 1) * (2 ^ a * p ^ i - 2 ^ b * p ^ j)
      = p ^ m * (2 ^ (k + 1) - p) - 2 ^ (k + 1) + 1 := by
    linear_combination (-1 : ℤ) * E
  have h2A : 2 * (2 : ℤ) ^ a ≤ 2 ^ (k + 1) := by
    rw [pow_succ]; have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ha; linarith
  have h2B : 2 * (2 : ℤ) ^ b ≤ 2 ^ (k + 1) := by
    rw [pow_succ]; have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hb; linarith
  have hBpar : (2 : ℤ) ^ b = 1 ∨ (2 : ℤ) ^ b % 2 = 0 := by
    rcases b with _ | b
    · left; simp
    · right; rw [pow_succ]; simp
  have hApar : (2 : ℤ) ^ a = 1 ∨ (2 : ℤ) ^ a % 2 = 0 := by
    rcases a with _ | a
    · left; simp
    · right; rw [pow_succ]; simp
  -- Step 1
  have him : i = m := by
    rcases lt_or_le ((2 : ℤ) ^ (k + 1)) (2 * p) with hlt | hge
    · exact gc_step1_small (p : ℤ) _ _ _ i j m hp5 hpodd hm hpNz hlt (one_le_pow₀ (by norm_num))
        h2A (one_le_pow₀ (by norm_num)) h2B hBpar hN4 hi F
    · have h22 : 2 * (p : ℤ) + 2 ≤ 2 ^ (k + 1) := by omega
      exact big_i (p : ℤ) _ _ _ i j m (by linarith) h22 (by positivity) h2A (by positivity) hi F
  subst him
  -- p^j ∣ N - 1
  have hdivN : (p : ℤ) ^ j ∣ 2 ^ (k + 1) - 1 := by
    obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    refine ⟨p ^ d * (2 ^ (k + 1) - p) - (p - 1) * (2 ^ a * p ^ d - 2 ^ b), ?_⟩
    rw [pow_add] at F
    linear_combination F
  have hPjN : (p : ℤ) ^ j ≤ 2 ^ (k + 1) - 1 :=
    Int.le_of_dvd (by linarith) hdivN
  -- Step 2: normal form
  set S : ℤ := ∑ t ∈ Finset.range i, (p : ℤ) ^ t with hSdef
  have hS : ((p : ℤ) - 1) * S = p ^ i - 1 := by rw [mul_comm]; exact geom_sum_mul (p : ℤ) i
  have hNG : (2 : ℤ) ^ (k + 1) = 2 ^ (k + 1 - a) * 2 ^ a := by
    rw [← pow_add]; congr 1; omega
  have hG2 : (2 : ℤ) ≤ 2 ^ (k + 1 - a) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1 - a) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGe : (2 : ℤ) ^ (k + 1 - a) % 2 = 0 := by
    rw [show k + 1 - a = (k - a) + 1 by omega, pow_succ]; simp
  have hPjp : (p : ℤ) ^ j = 1 ∨ ∃ Q, (p : ℤ) ^ j = p * Q := by
    rcases j with _ | j
    · left; simp
    · right; exact ⟨p ^ j, by ring⟩
  have H0 : ((p : ℤ) - 1) * (2 ^ b * p ^ j)
      = (p - 2 ^ a * (2 ^ (k + 1 - a) + 1 - p)) * p ^ i + 2 ^ (k + 1 - a) * 2 ^ a - 1 := by
    rw [hNG] at F; linear_combination (-1 : ℤ) * F
  obtain ⟨hGle, K3⟩ := gc_reduce (p : ℤ) (2 ^ a) (2 ^ b) (2 ^ (k + 1 - a)) (p ^ j) S i hp5 hpodd hm
    (one_le_pow₀ (by norm_num)) hApar hG2 hGe (one_le_pow₀ (by norm_num)) (by rw [← hNG]; exact h2B)
    (one_le_pow₀ (by linarith)) hPjp (by rw [← hNG]; exact hpNz) hS H0
  -- facts about R = p S + 1
  have hR : (p * S + 1) * ((p : ℤ) - 1) = p ^ (i + 1) - 1 := by
    rw [pow_succ]; linear_combination p * hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun t _ => pow_nonneg (by positivity) t)
  have hpS0 : 0 ≤ (p : ℤ) * S := mul_nonneg (by positivity) hS0
  have hR0 : 0 < (p : ℤ) * S + 1 := by linarith
  have hRm : (p : ℤ) ^ i < p * S + 1 := by
    have h1 : (1 : ℤ) < p ^ i := one_lt_pow₀ (by linarith) (by omega)
    have h2 : ((p : ℤ) - 1) * (p * S + 1 - p ^ i) = p ^ i - 1 := by
      rw [pow_succ] at hR; linear_combination hR
    refine lt_of_not_le (fun hc => ?_)
    have : ((p : ℤ) - 1) * (p * S + 1 - p ^ i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hwS : 0 ≤ ((p : ℤ) - 1 - 2 ^ (k + 1 - a)) * S := mul_nonneg (by linarith) hS0
  have hAX : (2 : ℤ) ^ a ≤ 2 ^ a * (((p : ℤ) - 1 - 2 ^ (k + 1 - a)) * S + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hPjm : (p : ℤ) ^ j ≤ p ^ i := pow_le_pow_right₀ (by linarith) hj
  have hpar := gc_geom_parity (p : ℤ) hpodd i
  rw [← hSdef] at hpar
  rcases Nat.even_or_odd i with hev | hodd_i
  · -- m even: R is odd
    have hRodd : ((p : ℤ) * S + 1) % 2 = 1 := by
      obtain ⟨t, ht⟩ := hev
      have : (i : ℤ) % 2 = 0 := by rw [ht]; push_cast; omega
      have hS2 : S % 2 = 0 := by omega
      rw [Int.add_emod, Int.mul_emod, hS2]; simp
    rcases le_total a b with hab | hab
    · -- A ∣ B, so A ∣ R
      have hAB : (2 : ℤ) ^ a ∣ 2 ^ b := pow_dvd_pow 2 hab
      have hAR : (2 : ℤ) ^ a ∣ p * S + 1 := by
        have : (p : ℤ) * S + 1 = 2 ^ b * p ^ j - 2 ^ a * ((p - 1 - 2 ^ (k + 1 - a)) * S + 1) := by
          linarith
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hAB _) (dvd_mul_right _ _)
      rcases hApar with hA1 | hA2
      · rw [hA1] at hNG; linarith
      · obtain ⟨c, hc⟩ := hAR
        rw [hc, Int.mul_emod, hA2] at hRodd; simp at hRodd
    · -- B ∣ A, so B ∣ R; R odd forces B = 1
      have hBA : (2 : ℤ) ^ b ∣ 2 ^ a := pow_dvd_pow 2 hab
      have hBR : (2 : ℤ) ^ b ∣ p * S + 1 := by
        have : (p : ℤ) * S + 1 = 2 ^ b * p ^ j - 2 ^ a * ((p - 1 - 2 ^ (k + 1 - a)) * S + 1) := by
          linarith
        rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hBA _)
      rcases hBpar with hB1 | hB2
      · rw [hB1] at K3
        have : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
        linarith
      · obtain ⟨c, hc⟩ := hBR
        rw [hc, Int.mul_emod, hB2] at hRodd; simp at hRodd
  · -- m odd
    obtain ⟨r, hr⟩ := hodd_i
    have hr2 : 2 ≤ r := by omega
    have hv2m : 2 ^ padicValNat 2 (i + 1) ≤ i + 1 := gc_pow_val_le _ (by omega)
    have hv2p : 2 ^ padicValNat 2 (p + 1) ≤ p + 1 := gc_pow_val_le _ (by omega)
    rcases le_total a b with hab | hab
    · -- Step 4
      have hAB : (2 : ℤ) ^ a ∣ 2 ^ b := pow_dvd_pow 2 hab
      have hAR : (2 : ℤ) ^ a ∣ p * S + 1 := by
        have : (p : ℤ) * S + 1 = 2 ^ b * p ^ j - 2 ^ a * ((p - 1 - 2 ^ (k + 1 - a)) * S + 1) := by
          linarith
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hAB _) (dvd_mul_right _ _)
      have hval := gc_R_two_adic hp (by omega) ⟨r, hr⟩ _ hR0 hR hAR
      have hAb : 2 * 2 ^ a ≤ (p + 1) * (i + 1) := by
        calc 2 * 2 ^ a = 2 ^ (a + 1) := by ring
          _ ≤ 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (i + 1)) :=
            Nat.pow_le_pow_right (by norm_num) hval
          _ = 2 ^ padicValNat 2 (p + 1) * 2 ^ padicValNat 2 (i + 1) := by ring
          _ ≤ (p + 1) * (i + 1) := Nat.mul_le_mul hv2p hv2m
      have hAbz : 2 * (2 : ℤ) ^ a ≤ (p + 1) * ((i : ℤ) + 1) := by exact_mod_cast hAb
      have hpow : ((i : ℤ) + 1) ^ 2 ≤ 8 * (p : ℤ) ^ (i - 4) := by
        have h1 := gc_five_pow2 (i - 4) (by omega)
        have h2 : 5 ^ (i - 4) ≤ p ^ (i - 4) := Nat.pow_le_pow_left h5 _
        have h3 : (i + 1) ^ 2 ≤ 8 * p ^ (i - 4) := by
          rw [show i + 1 = i - 4 + 5 by omega]; omega
        exact_mod_cast h3
      exact gc_step4_odd (p : ℤ) (2 ^ a) (2 ^ b) (2 ^ (k + 1 - a)) (p ^ j) S i hp5 (by omega)
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hGle (by rw [← hNG]; exact h2B)
        (one_le_pow₀ (by linarith)) (by rw [← hNG]; exact hPjN) hS hAbz hpow K3
    · -- Step 5: B ∣ A
      rcases eq_or_lt_of_le hab with hab' | hab'
      · -- a = b falls under Step 4 too; handle directly
        subst hab'
        have hAR : (2 : ℤ) ^ b ∣ p * S + 1 := by
          have : (p : ℤ) * S + 1 = 2 ^ b * p ^ j - 2 ^ b * ((p - 1 - 2 ^ (k + 1 - b)) * S + 1) := by
            linarith
          rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
        have hval := gc_R_two_adic hp (by omega) ⟨r, hr⟩ _ hR0 hR hAR
        have hAb : 2 * 2 ^ b ≤ (p + 1) * (i + 1) := by
          calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
            _ ≤ 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (i + 1)) :=
              Nat.pow_le_pow_right (by norm_num) hval
            _ = 2 ^ padicValNat 2 (p + 1) * 2 ^ padicValNat 2 (i + 1) := by ring
            _ ≤ (p + 1) * (i + 1) := Nat.mul_le_mul hv2p hv2m
        have hAbz : 2 * (2 : ℤ) ^ b ≤ (p + 1) * ((i : ℤ) + 1) := by exact_mod_cast hAb
        have hpow : ((i : ℤ) + 1) ^ 2 ≤ 8 * (p : ℤ) ^ (i - 4) := by
          have h1 := gc_five_pow2 (i - 4) (by omega)
          have h2 : 5 ^ (i - 4) ≤ p ^ (i - 4) := Nat.pow_le_pow_left h5 _
          have h3 : (i + 1) ^ 2 ≤ 8 * p ^ (i - 4) := by
            rw [show i + 1 = i - 4 + 5 by omega]; omega
          exact_mod_cast h3
        exact gc_step4_odd (p : ℤ) (2 ^ b) (2 ^ b) (2 ^ (k + 1 - b)) (p ^ j) S i hp5 (by omega)
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hGle (by rw [← hNG]; exact h2B)
          (one_le_pow₀ (by linarith)) (by rw [← hNG]; exact hPjN) hS hAbz hpow K3
      · -- b < a
        have hAE : (2 : ℤ) ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
        have hE2 : (2 : ℤ) ≤ 2 ^ (a - b) := by
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a - b) := pow_le_pow_right₀ (by norm_num) (by omega)
        -- w is even: G = p - 1 or G ≤ p - 3
        rcases (by omega : (2 : ℤ) ^ (k + 1 - a) = p - 1 ∨ 2 ≤ (p : ℤ) - 1 - 2 ^ (k + 1 - a))
          with hw0 | hw2
        · -- Step 5b
          have hBR : (2 : ℤ) ^ b ∣ p * S + 1 := by
            have hBA : (2 : ℤ) ^ b ∣ 2 ^ a := pow_dvd_pow 2 hab
            have : (p : ℤ) * S + 1 = 2 ^ b * p ^ j - 2 ^ a * ((p - 1 - 2 ^ (k + 1 - a)) * S + 1) := by
              linarith
            rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hBA _)
          have hval := gc_R_two_adic hp (by omega) ⟨r, hr⟩ _ hR0 hR hBR
          obtain ⟨s, hsdef⟩ : ∃ s, k + 1 - a = s := ⟨_, rfl⟩
          have hw0' : (2 : ℤ) ^ s = p - 1 := by rw [← hsdef]; exact hw0
          have hps : p = 2 ^ s + 1 := by
            have : ((p : ℕ) : ℤ) = ((2 ^ s + 1 : ℕ) : ℤ) := by push_cast; linarith
            exact_mod_cast this
          have hs2 : 2 ≤ s := by
            rcases le_or_lt 2 s with hc | hc
            · exact hc
            · interval_cases s <;> omega
          have hv1 : padicValNat 2 (p + 1) = 1 := by
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
            rw [hps, show 2 ^ (s' + 2) + 1 + 1 = 2 * (2 * 2 ^ s' + 1) by ring,
              padicValNat.mul (by norm_num) (by omega), padicValNat_self,
              padicValNat.eq_zero_of_not_dvd (by omega)]
          have hBm : 2 ^ b ≤ i + 1 := by
            calc 2 ^ b ≤ 2 ^ padicValNat 2 (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ ≤ i + 1 := hv2m
          have hBmz : (2 : ℤ) ^ b ≤ (i : ℤ) + 1 := by exact_mod_cast hBm
          -- j ≥ 1
          have hj1 : 1 ≤ j := by
            rcases j with _ | j
            · exfalso
              simp only [pow_zero, mul_one] at K3
              have : (2 : ℤ) ^ b < 2 ^ a := pow_lt_pow_right₀ (by norm_num) hab'
              linarith
            · omega
          have hdivNn : p ^ j ∣ 2 ^ (k + 1) - 1 := by
            have h1 : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) - 1 := by
              rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
            have : ((p ^ j : ℕ) : ℤ) ∣ ((2 ^ (k + 1) - 1 : ℕ) : ℤ) := by
              rw [h1]; exact_mod_cast hdivN
            exact Int.natCast_dvd_natCast.mp this
          obtain ⟨x, hKx, hx1, hpjx⟩ := gc_order hp hps hs2 hj1 (by omega) hdivNn
          have h16 : 16 ^ x ≤ 2 ^ (k + 1) := by
            rw [hKx, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right x (by omega : 4 ≤ 2 * s))
          have hx3 : x ^ 3 ≤ 2 ^ (k + 1) := le_trans (gc_cube_le x) h16
          have hx3z : (x : ℤ) ^ 3 ≤ ((p : ℤ) - 1) * 2 ^ a := by
            have : ((x ^ 3 : ℕ) : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hx3
            push_cast at this
            rw [hNG, hw0] at this; linarith
          have hpjxz : (p : ℤ) ^ j ≤ p * x := by exact_mod_cast hpjx
          have hpr : (i : ℤ) + 1 ≤ (p : ℤ) ^ r := by
            have h1 := gc_five_pow r (by omega)
            have h2 : 5 ^ r ≤ p ^ r := Nat.pow_le_pow_left h5 _
            have : i + 1 ≤ p ^ r := by omega
            exact_mod_cast this
          have hpr2 : (p : ℤ) ^ 2 ≤ p ^ r := pow_le_pow_right₀ (by linarith) hr2
          rw [hw0] at K3
          exact gc_step5b (p : ℤ) (2 ^ a) (2 ^ b) (p ^ j) S x i r hp5 hr hr2
            (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
            hBmz hpjxz hpr hpr2 hx3z hS K3
        · -- Step 5a
          exact gc_step5a (p : ℤ) (2 ^ a) (2 ^ b) (2 ^ (a - b)) (2 ^ (k + 1 - a)) S j i hp5 hm hj
            (one_le_pow₀ (by norm_num)) hE2 hAE hw2 hS K3

/-- **Main theorem.** For an odd prime `p`, `k ≥ 1` and `m ≥ 2`, the number `2^k p^m` is hybrid
iff `m = 2` and `p = 2^(k+1) - 1`, or `n = 54` or `n = 864`. -/
theorem hybrid_complete {p k m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    IsHybrid (2 ^ k * p ^ m) ↔
      (m = 2 ∧ p + 1 = 2 ^ (k + 1)) ∨ (p = 3 ∧ m = 3 ∧ (k = 1 ∨ k = 5)) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · rw [m2_complete hp hodd hk]
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨-, h, -⟩)
      · exact h
      · omega
  · rw [m3_complete hp hodd hk]
    constructor
    · rintro ⟨h3, hk'⟩; exact Or.inr ⟨h3, rfl, hk'⟩
    · rintro (⟨h, -⟩ | ⟨h3, -, hk'⟩)
      · omega
      · exact ⟨h3, hk'⟩
  · have hrhs : ¬ ((m = 2 ∧ p + 1 = 2 ^ (k + 1)) ∨ (p = 3 ∧ m = 3 ∧ (k = 1 ∨ k = 5))) := by
      rintro (⟨h, -⟩ | ⟨-, h, -⟩) <;> omega
    rw [iff_false_right hrhs]
    have h2 := hp.two_le
    rcases (by omega : p = 3 ∨ 5 ≤ p ∨ p = 4) with rfl | h5 | h4
    · rw [p3_complete hk hm]; omega
    · obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
      have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rcases (by omega : 2 ^ (k + 1) < p ∨ p + 1 = 2 ^ (k + 1) ∨ p + 3 ≤ 2 ^ (k + 1)) with h | h | h
      · exact caseA hp hodd hk hm h
      · intro hh
        have := (caseB hp hk hm h).1 hh
        omega
      · exact caseC_general hp h5 hk hm4 h
    · subst h4; exact absurd hp (by decide)

/-! ## Sanity checks: the statements are not vacuous -/

-- 196 = 2^2 * 7^2 is hybrid (Mersenne case, m = 2)
example : IsHybrid (2 ^ 2 * 7 ^ 2) :=
  (caseB (by decide) (by norm_num) le_rfl (by norm_num)).2 (Or.inl rfl)

-- 54 = 2 * 3^3 is hybrid
example : IsHybrid (2 ^ 1 * 3 ^ 3) :=
  (caseB (by decide) le_rfl (by norm_num) (by norm_num)).2 (Or.inr ⟨rfl, rfl, rfl⟩)

-- 2 * 5^2 = 50 is not hybrid (case A: 5 > 2^2)
example : ¬ IsHybrid (2 ^ 1 * 5 ^ 2) :=
  caseA (by decide) (by norm_num) le_rfl le_rfl (by norm_num)

#print axioms caseA
#print axioms caseB
-- 18 = 2 * 3^2 is hybrid (p = 3 family)
example : IsHybrid (2 ^ 1 * 3 ^ 2) := (p3_complete le_rfl le_rfl).2 (Or.inl ⟨rfl, Or.inl rfl⟩)

-- 864 = 2^5 * 3^3 is hybrid (the only solution with p + 3 ≤ 2^(k+1), m = 3)
example : IsHybrid (2 ^ 5 * 3 ^ 3) :=
  (m3_complete (by decide) (by norm_num) (by norm_num)).2 ⟨rfl, Or.inr rfl⟩

#print axioms m2_complete
#print axioms m3_complete
#print axioms p3_complete
#print axioms p5_complete
#print axioms caseBig
#print axioms caseC_general
#print axioms hybrid_complete
