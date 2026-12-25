import HybridNearPerfect

/-!
# Hybrid near-perfect numbers with exactly two distinct prime factors

`IsHybrid n` (from `HybridNearPerfect.lean`): `σ(n) = 2n + d₁ - d₂` for distinct divisors
`d₁, d₂` of `n`; here `n` itself is allowed as a divisor.
`IsHybridProper n`: the same with `d₁, d₂` proper divisors.

Definition (i), `n` itself allowed as a divisor (`IsHybrid`):
* `odd_complete`: part (a), `n = p^a q^b` odd: only `45, 135, 675, 1125`.
* `k1_complete`: part (b), `n = 2^k p`: three explicit families A, B, C.
* `two_prime_complete`: everything together, for every `n` with exactly two prime factors.

Definition (ii), `d₁, d₂ < n` (`IsHybridProper`):
* `k1_complete_proper`: the same families, with `a < k` in family C.
* `hybrid_complete_proper`: `n = 2^k p^m`, `m ≥ 2`: the Mersenne family and `54`.
* `two_prime_complete_proper`: everything together.
* `two_prime_compare`: the two definitions differ exactly at `24` and `864`.
-/

open ArithmeticFunction Finset

/-- Hybrid with *proper* divisors `d₁, d₂`. -/
def IsHybridProper (n : ℕ) : Prop :=
  ∃ d₁ d₂ : ℕ, d₁ ∣ n ∧ d₂ ∣ n ∧ d₁ ≠ n ∧ d₂ ≠ n ∧ d₁ ≠ d₂ ∧
    ((σ 1 n : ℕ) : ℤ) = 2 * (n : ℤ) + d₁ - d₂

lemma IsHybridProper.isHybrid {n : ℕ} (h : IsHybridProper n) : IsHybrid n := by
  obtain ⟨d₁, d₂, h₁, h₂, -, -, h₃, h₄⟩ := h
  exact ⟨d₁, d₂, h₁, h₂, h₃, h₄⟩

/-! ## Two general lemmas on `d₂` -/

/-- `d₂ = n` never happens: `σ(n) = n + d₁` with `d₁ ∣ n`, `d₁ ≠ n` forces `n` to be prime. -/
lemma d2_ne_self {n d₁ : ℕ} (_hn : 1 < n) (hnp : ¬ n.Prime) (h₁ : d₁ ∣ n) (hne : d₁ ≠ n)
    (hσ : ((σ 1 n : ℕ) : ℤ) = 2 * (n : ℤ) + d₁ - n) : False := by
  have h1 : σ 1 n = ∑ x ∈ n.divisors, x := sigma_one_apply n
  have h2 : ∑ x ∈ n.divisors, x = ∑ x ∈ n.properDivisors, x + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have h3 : ∑ x ∈ n.properDivisors, x = d₁ := by omega
  have h4 : (∑ x ∈ n.properDivisors, x) ∣ n := h3 ▸ h₁
  rcases Nat.sum_properDivisors_dvd h4 with h5 | h5
  · exact hnp (Nat.sum_properDivisors_eq_one_iff_prime.1 h5)
  · exact hne (h3 ▸ h5)

lemma not_prime_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < p ^ a * q ^ b ∧ ¬ (p ^ a * q ^ b).Prime := by
  have h1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  have h2 : 1 < q ^ b := Nat.one_lt_pow (by omega) hq.one_lt
  exact ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩

/-- `σ(p^a q^b) (p-1)(q-1) = (p^(a+1)-1)(q^(b+1)-1)`. -/
lemma sigma_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((σ 1 (p ^ a * q ^ b) : ℕ) : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1))
      = ((p : ℤ) ^ (a + 1) - 1) * ((q : ℤ) ^ (b + 1) - 1) := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  push_cast
  rw [← geom_sum_mul (p : ℤ) (a + 1), ← geom_sum_mul (q : ℤ) (b + 1)]
  ring

lemma dvd_form2 {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime) (h : d ∣ p ^ a * q ^ b) :
    ∃ i ≤ a, ∃ j ≤ b, d = p ^ i * q ^ j := by
  obtain ⟨y, z, hy, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).1 hz
  exact ⟨i, hi, j, hj, rfl⟩

/-- The cofactor of `d₂` is either `1` or at least the smaller prime. -/
lemma cofactor_ge {p q a b e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : e ∣ p ^ a * q ^ b) (h1 : e ≠ 1) : p ≤ e := by
  have hr := Nat.minFac_prime h1
  have hre : e.minFac ∣ e := Nat.minFac_dvd e
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd he
    have h2 : 0 < p ^ a * q ^ b := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    omega)
  have hle : e.minFac ≤ e := Nat.le_of_dvd he0 hre
  rcases (Nat.Prime.dvd_mul hr).1 (hre.trans he) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h); omega
  · have := (Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h); omega

/-! ## Part (a), step 1: reduction to `(3,5)` and `(3,7)` -/

set_option maxHeartbeats 1000000 in
/-- An odd hybrid number with two primes `p < q` has `(p, q) = (3, 5)` or `(3, 7)`. -/
theorem odd_reduce {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : IsHybrid (p ^ a * q ^ b)) :
    p = 3 ∧ (q = 5 ∨ q = 7) := by
  obtain ⟨d₁, d₂, h₁, ⟨e, he⟩, hne, hσ⟩ := h
  have hs := sigma_two (a := a) (b := b) hp hq hpq.ne
  obtain ⟨hn1, hnp⟩ := not_prime_two hp hq ha hb
  have he1 : e ≠ 1 := by
    rintro rfl
    rw [mul_one] at he
    subst he
    exact d2_ne_self hn1 hnp h₁ hne hσ
  have hpe : p ≤ e := cofactor_ge hp hq hpq ⟨d₂, by rw [he]; ring⟩ he1
  have hd1 : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos h₁ (by omega)
  -- p * d₂ ≤ n
  have hpd : p * d₂ ≤ p ^ a * q ^ b := by
    rw [he]; calc p * d₂ ≤ e * d₂ := Nat.mul_le_mul_right _ hpe
      _ = d₂ * e := by ring
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  obtain ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
  have hq5 : p + 2 ≤ q := by omega
  -- upper bound for σ
  have hA : (1 : ℤ) ≤ (p : ℤ) ^ a := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hB : (1 : ℤ) ≤ (q : ℤ) ^ b := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
  have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqz : (p : ℤ) + 2 ≤ q := by exact_mod_cast hq5
  have hpdz : (p : ℤ) * d₂ ≤ (p : ℤ) ^ a * (q : ℤ) ^ b := by exact_mod_cast hpd
  have hd1z : (1 : ℤ) ≤ d₁ := by exact_mod_cast hd1
  push_cast at hσ
  rw [hσ, pow_succ, pow_succ] at hs
  set A : ℤ := (p : ℤ) ^ a
  set B : ℤ := (q : ℤ) ^ b
  set P : ℤ := (p : ℤ)
  set Q : ℤ := (q : ℤ)
  have hn : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
  have hup : (A * P - 1) * (B * Q - 1) < P * Q * (A * B) := by
    have h1 : 1 ≤ A * P := one_le_mul_of_one_le_of_one_le hA (by linarith)
    have h2 : 1 < B * Q := by
      calc (1 : ℤ) < Q := by linarith
        _ ≤ B * Q := le_mul_of_one_le_left (by linarith) hB
    have h3 : (A * P - 1) * (B * Q - 1) = P * Q * (A * B) - A * P - B * Q + 1 := by ring
    linarith
  have hw : 0 < (P - 1) * (Q - 1) := mul_pos (by linarith) (by linarith)
  have hlow : (2 * P - 1) * (A * B) < P * (2 * (A * B) + d₁ - d₂) := by
    have h1 : 0 < P * (d₁ : ℤ) := mul_pos (by linarith) (by linarith)
    have h2 : P * (2 * (A * B) + d₁ - d₂) = 2 * P * (A * B) + P * d₁ - P * d₂ := by ring
    rw [h2]; linarith
  -- key inequality, free of a and b
  have hkey : (2 * P - 1) * ((P - 1) * (Q - 1)) < P * (P * Q) := by
    have h1 := mul_lt_mul_of_pos_right hlow hw
    have h2 : P * (2 * (A * B) + d₁ - d₂) * ((P - 1) * (Q - 1))
        = P * ((A * P - 1) * (B * Q - 1)) := by rw [← hs]; ring
    have h3 : P * ((A * P - 1) * (B * Q - 1)) < P * (P * Q * (A * B)) :=
      mul_lt_mul_of_pos_left hup (by linarith)
    have h4 : (A * B) * ((2 * P - 1) * ((P - 1) * (Q - 1))) < (A * B) * (P * (P * Q)) := by
      calc _ = (2 * P - 1) * (A * B) * ((P - 1) * (Q - 1)) := by ring
        _ < _ := h1
        _ = _ := h2
        _ < _ := h3
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h4 (by linarith)
  have hP : p = 3 := by
    by_contra hc
    have hP5 : (5 : ℤ) ≤ P := by
      have h5 : 5 ≤ p := by omega
      have h5' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast h5
      exact h5'
    have e1 : 0 ≤ (Q - 7) * (P ^ 2 - 3 * P + 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  refine ⟨hP, ?_⟩
  have hP' : P = 3 := by simp only [P, hP]; norm_num
  rw [hP'] at hkey
  have hQ : Q < 10 := by linarith
  have hq10 : q < 10 := by
    have hQ' : (q : ℤ) < 10 := hQ
    exact_mod_cast hQ'
  interval_cases q <;> first | omega | (exact absurd hq (by decide))

/-! ## Part (a), step 2: how large a prime power dividing `y^c - 1` can be -/

/-- Lifting the exponent: if `y = r u + 1` with `r ∤ u`, `r` an odd prime,
then `r^i ∣ y^c - 1` forces `r^i ≤ r c`. -/
lemma lte_bound {r y u c i : ℕ} (hr : r.Prime) (hodd : Odd r) (hy : y = r * u + 1)
    (hu0 : 0 < u) (hu : ¬ r ∣ u) (hc : 1 ≤ c) (h : (r : ℤ) ^ i ∣ (y : ℤ) ^ c - 1) :
    (r : ℤ) ^ i ≤ r * c := by
  haveI := Fact.mk hr
  have hy1 : 1 < y := by have := Nat.mul_pos hr.pos hu0; omega
  have hyc : 1 < y ^ c := Nat.one_lt_pow (by omega) hy1
  have hN : r ^ i ∣ y ^ c - 1 := by
    have h1 : ((y ^ c - 1 : ℕ) : ℤ) = (y : ℤ) ^ c - 1 := by
      rw [Nat.cast_sub hyc.le]; push_cast; ring
    rw [← h1] at h
    exact_mod_cast h
  have hysub : y - 1 = r * u := by omega
  have hry : ¬ r ∣ y := by
    intro hd
    have : r ∣ 1 := (Nat.dvd_add_right (Dvd.intro u rfl)).1 (hy ▸ hd)
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  have key := padicValNat.pow_sub_pow (p := r) hodd (x := y) (y := 1) hy1
    (by rw [hysub]; exact Dvd.intro u rfl) hry (n := c) (by omega)
  rw [one_pow, hysub, padicValNat.mul hr.ne_zero (by omega), padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hu] at key
  have hiv : i ≤ padicValNat r (y ^ c - 1) := (padicValNat_dvd_iff_le (by omega)).1 hN
  have hv : r ^ (padicValNat r c) ≤ c := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : r ^ i ≤ r * c := by
    calc r ^ i ≤ r ^ (1 + padicValNat r c) := Nat.pow_le_pow_right hr.pos (by omega)
      _ = r * r ^ (padicValNat r c) := by rw [pow_add, pow_one]
      _ ≤ r * c := Nat.mul_le_mul_left _ hv
  exact_mod_cast h2

/-- The same with `x` in place of `y = x^t` (`t` is a multiple of the order of `x` mod `r`). -/
lemma lte_bound' {r x t u c i : ℕ} (hr : r.Prime) (hodd : Odd r) (hy : x ^ t = r * u + 1)
    (hu0 : 0 < u) (hu : ¬ r ∣ u) (hc : 1 ≤ c) (h : (r : ℤ) ^ i ∣ (x : ℤ) ^ c - 1) :
    (r : ℤ) ^ i ≤ r * c := by
  refine lte_bound (y := x ^ t) hr hodd hy hu0 hu hc (h.trans ?_)
  have h1 : ((x ^ t : ℕ) : ℤ) ^ c = ((x : ℤ) ^ c) ^ t := by push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1]
  simpa using sub_dvd_pow_sub_pow ((x : ℤ) ^ c) 1 t

lemma b37 {c i : ℕ} (hc : 1 ≤ c) (h : (3 : ℤ) ^ i ∣ 7 ^ c - 1) : (3 : ℤ) ^ i ≤ 3 * c := by
  have := lte_bound' (r := 3) (x := 7) (t := 1) (u := 2) (c := c) (i := i) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hc (by exact_mod_cast h)
  exact_mod_cast this

lemma b73 {c i : ℕ} (hc : 1 ≤ c) (h : (7 : ℤ) ^ i ∣ 3 ^ c - 1) : (7 : ℤ) ^ i ≤ 7 * c := by
  have := lte_bound' (r := 7) (x := 3) (t := 6) (u := 104) (c := c) (i := i) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hc (by exact_mod_cast h)
  exact_mod_cast this

lemma b35 {c i : ℕ} (hc : 1 ≤ c) (h : (3 : ℤ) ^ i ∣ 5 ^ c - 1) : (3 : ℤ) ^ i ≤ 3 * c := by
  have := lte_bound' (r := 3) (x := 5) (t := 2) (u := 8) (c := c) (i := i) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hc (by exact_mod_cast h)
  exact_mod_cast this

lemma b53 {c i : ℕ} (hc : 1 ≤ c) (h : (5 : ℤ) ^ i ∣ 3 ^ c - 1) : (5 : ℤ) ^ i ≤ 5 * c := by
  have := lte_bound' (r := 5) (x := 3) (t := 4) (u := 16) (c := c) (i := i) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hc (by exact_mod_cast h)
  exact_mod_cast this

/-- If `r^i ∣ r (Y - 1)` then `r^i ≤ r * (bound for r^(i-1))`. -/
lemma shift_bound {r : ℕ} (hr : 1 ≤ r) {i : ℕ} {Y C : ℤ} (hC : 1 ≤ C)
    (hb : ∀ i' : ℕ, (r : ℤ) ^ i' ∣ Y → (r : ℤ) ^ i' ≤ C) (h : (r : ℤ) ^ i ∣ r * Y) :
    (r : ℤ) ^ i ≤ r * C := by
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  cases i with
  | zero => rw [pow_zero]; nlinarith
  | succ i =>
    rw [pow_succ, mul_comm] at h ⊢
    exact mul_le_mul_of_nonneg_left (hb i ((mul_dvd_mul_iff_left (by omega)).1 h)) (by omega)

/-! ## Part (a), step 3: exponentials beat linear functions -/

lemma g1 (a : ℕ) (h : 7 ≤ a) : (250 : ℤ) * (a + 1) ≤ 3 ^ a - 7 := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g2 (b : ℕ) (h : 1 ≤ b) : (2 : ℤ) * (b + 1) ≤ 7 ^ b - 3 := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g3 (b : ℕ) (h : 4 ≤ b) : (400 : ℤ) * (b + 1) ≤ 7 ^ b - 3 := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g4 (a : ℕ) (h : 2 ≤ a) : (2 : ℤ) * (a + 1) ≤ 3 * (3 ^ a - 7) := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g5 (a : ℕ) (h : 6 ≤ a) : (50 : ℤ) * (a + 2) ≤ 3 ^ a - 1 := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g6 (b : ℕ) (h : 1 ≤ b) : (8 : ℤ) * (b + 1) ≤ 5 * 5 ^ b - 9 := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g7 (b : ℕ) (h : 4 ≤ b) : (600 : ℤ) * (b + 1) ≤ 5 * 5 ^ b - 9 := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g8 (a : ℕ) (h : 1 ≤ a) : (2 : ℤ) * (a + 2) ≤ 3 * (3 ^ a - 1) := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g9 (b : ℕ) (h : 1 ≤ b) : (4 : ℤ) * (b + 2) ≤ 3 * (5 ^ b - 1) := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g10 (a : ℕ) (h : 7 ≤ a) : (500 : ℤ) * (a + 1) ≤ 3 * 3 ^ a - 25 := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g11 (b : ℕ) (h : 6 ≤ b) : (1000 : ℤ) * (b + 2) ≤ 5 ^ b - 1 := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith
lemma g12 (a : ℕ) (h : 2 ≤ a) : (2 : ℤ) * (a + 1) ≤ 3 * (3 * 3 ^ a - 25) := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; push_cast; linarith

/-- Product of two lower bounds against `C x y + D`. -/
lemma prod_gt {X Y x y s t C D : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 0 < s) (ht : 0 < t)
    (hD : 0 ≤ D) (hX : s * x ≤ X) (hY : t * y ≤ Y) (hst : C + D < s * t)
    (h : X * Y ≤ C * (x * y) + D) : False := by
  have h1 : (s * x) * (t * y) ≤ X * Y :=
    mul_le_mul hX hY (by positivity) (le_trans (by positivity) hX)
  have hxy : 1 ≤ x * y := by nlinarith
  have h2 : (C + D) * (x * y) < (s * t) * (x * y) := mul_lt_mul_of_pos_right hst (by linarith)
  nlinarith

/-! ## Part (a), step 4: the three exponential equations -/

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- `q = 7`, `d₂ = n/3`: no solution. -/
lemma eq7 {a b i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : i ≤ a) (hj : j ≤ b)
    (h : (3 : ℤ) ^ a * 7 ^ b - 3 * 3 ^ a - 7 * 7 ^ b + 1 = 12 * (3 ^ i * 7 ^ j)) : False := by
  have h3 : (3 : ℤ) ^ i ∣ 7 ^ (b + 1) - 1 := by
    have e : (7 : ℤ) ^ (b + 1) - 1 = 3 ^ a * (7 ^ b - 3) - 3 ^ i * (12 * 7 ^ j) := by
      rw [pow_succ]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 3 hi).mul_right _) (Dvd.intro _ rfl)
  have h7 : (7 : ℤ) ^ j ∣ 3 ^ (a + 1) - 1 := by
    have e : (3 : ℤ) ^ (a + 1) - 1 = 7 ^ b * (3 ^ a - 7) - 7 ^ j * (12 * 3 ^ i) := by
      rw [pow_succ]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 7 hj).mul_right _) (Dvd.intro _ rfl)
  have k3 := b37 (by omega) h3
  have k7 := b73 (by omega) h7
  push_cast at k3 k7
  have hd : (3 : ℤ) ^ i * 7 ^ j ≤ (3 * (b + 1)) * (7 * (a + 1)) :=
    mul_le_mul k3 k7 (by positivity) (by positivity)
  have hprod : ((3 : ℤ) ^ a - 7) * (7 ^ b - 3) ≤ 252 * (((a : ℤ) + 1) * (b + 1)) + 20 := by
    linarith
  have ha2 : 2 ≤ a := by
    by_contra hc
    have : a = 1 := by omega
    subst this
    have := g2 b hb
    have h0 : (0 : ℤ) < 3 ^ i * 7 ^ j := by positivity
    push_cast at *
    nlinarith
  have ha6 : a < 7 := by
    by_contra hc
    exact prod_gt (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (g1 a (by omega)) (g2 b hb) (by norm_num) hprod
  have hb3 : b < 4 := by
    by_contra hc
    have hprod' : (3 * ((3 : ℤ) ^ a - 7)) * (7 ^ b - 3)
        ≤ 756 * (((a : ℤ) + 1) * (b + 1)) + 60 := by linarith
    have hs : (3 * ((3 : ℤ) ^ a - 7)) * (7 ^ b - 3) ≤ 760 * (((a : ℤ) + 1) * (b + 1)) := by
      have : (15 : ℤ) ≤ ((a : ℤ) + 1) * (b + 1) := by
        have h1 : (3 : ℤ) ≤ (a : ℤ) + 1 := by omega
        have h2 : (5 : ℤ) ≤ (b : ℤ) + 1 := by omega
        nlinarith
      linarith
    exact prod_gt (C := 760) (D := 0) (s := 2) (t := 400) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (g4 a ha2) (g3 b (by omega)) (by norm_num) (by linarith)
  have hN : 3 ^ a * 7 ^ b + 1 = 3 * 3 ^ a + 7 * 7 ^ b + 12 * (3 ^ i * 7 ^ j) := by
    zify; linarith
  have fin : ∀ a < 7, ∀ b < 4, ∀ i < 7, ∀ j < 4, 1 ≤ a → 1 ≤ b →
      3 ^ a * 7 ^ b + 1 ≠ 3 * 3 ^ a + 7 * 7 ^ b + 12 * (3 ^ i * 7 ^ j) := by decide +kernel
  exact fin a ha6 b hb3 i (by omega) j (by omega) ha hb hN

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- `q = 5`, `d₂ = n/3`, `a = a' + 1`: only `(a, b) = (2, 1), (3, 1)`. -/
lemma eq5a {a b i j : ℕ} (hb : 1 ≤ b) (hi : i ≤ a + 1) (hj : j ≤ b)
    (h : 5 * ((3 : ℤ) ^ a * 5 ^ b) - 9 * 3 ^ a - 5 * 5 ^ b + 1 = 8 * (3 ^ i * 5 ^ j)) :
    b = 1 ∧ (a = 1 ∨ a = 2) := by
  have h3 : ((3 : ℕ) : ℤ) ^ i ∣ (3 : ℕ) * (5 ^ (b + 1) - 1) := by
    push_cast
    have e : (3 : ℤ) * (5 ^ (b + 1) - 1)
        = 3 ^ (a + 1) * (5 * 5 ^ b - 9) - 3 ^ i * (24 * 5 ^ j) := by
      rw [pow_succ, pow_succ]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 3 hi).mul_right _) (Dvd.intro _ rfl)
  have h5 : (5 : ℤ) ^ j ∣ 3 ^ (a + 2) - 1 := by
    have e : (3 : ℤ) ^ (a + 2) - 1 = 5 ^ b * (5 * 3 ^ a - 5) - 5 ^ j * (8 * 3 ^ i) := by
      rw [pow_add]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 5 hj).mul_right _) (Dvd.intro _ rfl)
  have k3 := shift_bound (r := 3) (by norm_num) (C := 3 * ((b + 1 : ℕ) : ℤ))
    (by push_cast; linarith [Int.natCast_nonneg b])
    (fun i' hi' => by exact_mod_cast b35 (c := b + 1) (i := i') (by omega) (by exact_mod_cast hi')) h3
  have k5 := b53 (by omega) h5
  push_cast at k3 k5
  have hd : (3 : ℤ) ^ i * 5 ^ j ≤ (3 * (3 * (b + 1))) * (5 * (a + 2)) :=
    mul_le_mul k3 k5 (by positivity) (by positivity)
  have hprod : ((3 : ℤ) ^ a - 1) * (5 * 5 ^ b - 9) ≤ 360 * (((a : ℤ) + 2) * (b + 1)) + 8 := by
    linarith
  have h0 : (0 : ℤ) < 3 ^ i * 5 ^ j := by positivity
  have ha1 : 1 ≤ a := by
    by_contra hc
    have : a = 0 := by omega
    subst this
    rw [pow_zero] at h
    linarith
  have ha6 : a < 6 := by
    by_contra hc
    exact prod_gt (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (g5 a (by omega)) (g6 b hb) (by norm_num) hprod
  have hb3 : b < 4 := by
    by_contra hc
    exact prod_gt (C := 1080) (D := 24) (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (g8 a ha1) (g7 b (by omega)) (by norm_num) (by linarith)
  have hN : 5 * (3 ^ a * 5 ^ b) + 1 = 9 * 3 ^ a + 5 * 5 ^ b + 8 * (3 ^ i * 5 ^ j) := by
    zify; linarith
  have fin : ∀ a < 6, ∀ b < 4, ∀ i < 7, ∀ j < 4, 1 ≤ b →
      5 * (3 ^ a * 5 ^ b) + 1 = 9 * 3 ^ a + 5 * 5 ^ b + 8 * (3 ^ i * 5 ^ j) →
      b = 1 ∧ (a = 1 ∨ a = 2) := by decide +kernel
  exact fin a ha6 b hb3 i (by omega) j (by omega) hb hN

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- `q = 5`, `d₂ = n/5`, `b = b' + 1`: only `(a, b) = (3, 2), (2, 3)`. -/
lemma eq5b {a b i j : ℕ} (ha : 1 ≤ a) (hi : i ≤ a) (hj : j ≤ b + 1)
    (h : 3 * ((3 : ℤ) ^ a * 5 ^ b) - 3 * 3 ^ a - 25 * 5 ^ b + 1 = 8 * (3 ^ i * 5 ^ j)) :
    (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  have h3 : (3 : ℤ) ^ i ∣ 5 ^ (b + 2) - 1 := by
    have e : (5 : ℤ) ^ (b + 2) - 1 = 3 ^ a * (3 * 5 ^ b - 3) - 3 ^ i * (8 * 5 ^ j) := by
      rw [pow_add]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 3 hi).mul_right _) (Dvd.intro _ rfl)
  have h5 : ((5 : ℕ) : ℤ) ^ j ∣ (5 : ℕ) * (3 ^ (a + 1) - 1) := by
    push_cast
    have e : (5 : ℤ) * (3 ^ (a + 1) - 1)
        = 5 ^ (b + 1) * (3 * 3 ^ a - 25) - 5 ^ j * (40 * 3 ^ i) := by
      rw [pow_succ, pow_succ]; linarith
    rw [e]
    exact dvd_sub ((pow_dvd_pow 5 hj).mul_right _) (Dvd.intro _ rfl)
  have k3 := b35 (by omega) h3
  have k5 := shift_bound (r := 5) (by norm_num) (C := 5 * ((a + 1 : ℕ) : ℤ))
    (by push_cast; linarith [Int.natCast_nonneg a])
    (fun i' hi' => by exact_mod_cast b53 (c := a + 1) (i := i') (by omega) (by exact_mod_cast hi')) h5
  push_cast at k3 k5
  have hd : (3 : ℤ) ^ i * 5 ^ j ≤ (3 * (b + 2)) * (5 * (5 * (a + 1))) :=
    mul_le_mul k3 k5 (by positivity) (by positivity)
  have hprod : (3 * (3 : ℤ) ^ a - 25) * (5 ^ b - 1) ≤ 600 * (((a : ℤ) + 1) * (b + 2)) + 24 := by
    linarith
  have h0 : (0 : ℤ) < 3 ^ i * 5 ^ j := by positivity
  have hb1 : 1 ≤ b := by
    by_contra hc
    have : b = 0 := by omega
    subst this
    rw [pow_zero] at h
    linarith
  have ha2 : 2 ≤ a := by
    by_contra hc
    have : a = 1 := by omega
    subst this
    have h5b : (1 : ℤ) ≤ 5 ^ b := one_le_pow₀ (by norm_num)
    rw [pow_one] at h
    linarith
  have ha6 : a < 7 := by
    by_contra hc
    exact prod_gt (C := 1800) (D := 72) (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (g10 a (by omega)) (g9 b hb1) (by norm_num) (by linarith)
  have hb3 : b < 6 := by
    by_contra hc
    exact prod_gt (C := 1800) (D := 72) (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (g12 a ha2) (g11 b (by omega)) (by norm_num) (by linarith)
  have hN : 3 * (3 ^ a * 5 ^ b) + 1 = 3 * 3 ^ a + 25 * 5 ^ b + 8 * (3 ^ i * 5 ^ j) := by
    zify; linarith
  have fin : ∀ a < 7, ∀ b < 6, ∀ i < 7, ∀ j < 7, 1 ≤ a →
      3 * (3 ^ a * 5 ^ b) + 1 = 3 * 3 ^ a + 25 * 5 ^ b + 8 * (3 ^ i * 5 ^ j) →
      (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by decide +kernel
  exact fin a ha6 b hb3 i (by omega) j (by omega) ha hN

/-! ## Part (a), step 5: conclusion -/

lemma no_3_7 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ¬ IsHybrid (3 ^ a * 7 ^ b) := by
  rintro ⟨d₁, d₂, h₁, ⟨e, he⟩, hne, hσ⟩
  have h7 : Nat.Prime 7 := by decide
  have hs := sigma_two (a := a) (b := b) Nat.prime_three h7 (by norm_num)
  obtain ⟨hn1, hnp⟩ := not_prime_two Nat.prime_three h7 ha hb
  have he1 : e ≠ 1 := by
    rintro rfl
    rw [mul_one] at he
    subst he
    exact d2_ne_self hn1 hnp h₁ hne hσ
  have hoddn : (3 ^ a * 7 ^ b) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod]
  obtain ⟨i, hi, j, hj, rfl⟩ := dvd_form2 Nat.prime_three h7 h₁
  have hA : (1 : ℤ) ≤ 3 ^ a := one_le_pow₀ (by norm_num)
  have hB : (1 : ℤ) ≤ 7 ^ b := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℤ) < 3 ^ i * 7 ^ j := by positivity
  have hez : (3 : ℤ) ^ a * 7 ^ b = d₂ * e := by exact_mod_cast he
  push_cast at hσ hs
  rw [hσ, pow_succ, pow_succ] at hs
  have hs' : 12 * (2 * ((3 : ℤ) ^ a * 7 ^ b) + 3 ^ i * 7 ^ j - d₂)
      = 21 * (3 ^ a * 7 ^ b) - 3 * 3 ^ a - 7 * 7 ^ b + 1 := by linarith
  have hd2 : (3 : ℤ) ^ a * 7 ^ b < 4 * d₂ := by linarith
  have he4 : e < 4 := by
    have h1 : (d₂ : ℤ) * e < d₂ * 4 := by linarith
    have h2 : (e : ℤ) < 4 := lt_of_mul_lt_mul_left h1 (Int.natCast_nonneg _)
    exact_mod_cast h2
  have he3 : e = 3 := by
    interval_cases e
    · omega
    · exact absurd rfl he1
    · omega
    · rfl
  subst he3
  push_cast at hez
  exact eq7 ha hb hi hj (by linarith)

lemma only_3_5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : IsHybrid (3 ^ a * 5 ^ b)) :
    (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by
  obtain ⟨d₁, d₂, h₁, ⟨e, he⟩, hne, hσ⟩ := h
  have hs := sigma_two (a := a) (b := b) Nat.prime_three Nat.prime_five (by norm_num)
  obtain ⟨hn1, hnp⟩ := not_prime_two Nat.prime_three Nat.prime_five ha hb
  have he1 : e ≠ 1 := by
    rintro rfl
    rw [mul_one] at he
    subst he
    exact d2_ne_self hn1 hnp h₁ hne hσ
  have hoddn : (3 ^ a * 5 ^ b) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod]
  have h7n : ¬ 7 ∣ 3 ^ a * 5 ^ b := by
    intro h
    have h7 : Nat.Prime 7 := by decide
    rcases (Nat.Prime.dvd_mul h7).1 h with h | h
    · exact absurd (h7.dvd_of_dvd_pow h) (by decide)
    · exact absurd (h7.dvd_of_dvd_pow h) (by decide)
  obtain ⟨i, hi, j, hj, rfl⟩ := dvd_form2 Nat.prime_three Nat.prime_five h₁
  have hA : (1 : ℤ) ≤ 3 ^ a := one_le_pow₀ (by norm_num)
  have hB : (1 : ℤ) ≤ 5 ^ b := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℤ) < 3 ^ i * 5 ^ j := by positivity
  have hez : (3 : ℤ) ^ a * 5 ^ b = d₂ * e := by exact_mod_cast he
  push_cast at hσ hs
  rw [hσ, pow_succ, pow_succ] at hs
  have hs' : 8 * (2 * ((3 : ℤ) ^ a * 5 ^ b) + 3 ^ i * 5 ^ j - d₂)
      = 15 * (3 ^ a * 5 ^ b) - 3 * 3 ^ a - 5 * 5 ^ b + 1 := by linarith
  have hd2 : (3 : ℤ) ^ a * 5 ^ b < 8 * d₂ := by linarith
  have he8 : e < 8 := by
    have h1 : (d₂ : ℤ) * e < d₂ * 8 := by linarith
    have h2 : (e : ℤ) < 8 := lt_of_mul_lt_mul_left h1 (Int.natCast_nonneg _)
    exact_mod_cast h2
  have he35 : e = 3 ∨ e = 5 := by
    interval_cases e
    · omega
    · exact absurd rfl he1
    · omega
    · exact Or.inl rfl
    · omega
    · exact Or.inr rfl
    · omega
    · exact absurd ⟨d₂, by rw [he]; ring⟩ h7n
  rcases he35 with rfl | rfl
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    push_cast at hez
    rw [pow_succ] at hez hs'
    have := eq5a (a := a) (b := b) (i := i) (j := j) hb hi hj (by linarith)
    omega
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    push_cast at hez
    rw [pow_succ] at hez hs'
    have := eq5b (a := a) (b := b) (i := i) (j := j) ha hi hj (by linarith)
    omega

/-- The four odd solutions, with proper divisors `d₁, d₂`. -/
lemma odd_witnesses : IsHybridProper 45 ∧ IsHybridProper 135 ∧ IsHybridProper 675 ∧
    IsHybridProper 1125 :=
  ⟨⟨3, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel⟩,
   ⟨15, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel⟩,
   ⟨25, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel⟩,
   ⟨3, 225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel⟩⟩

/-- **Part (a).** For odd primes `p < q` and `a, b ≥ 1`, the number `p^a q^b` is hybrid iff
it is one of `45, 135, 675, 1125`. -/
theorem odd_complete {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsHybrid (p ^ a * q ^ b) ↔
      p ^ a * q ^ b = 45 ∨ p ^ a * q ^ b = 135 ∨ p ^ a * q ^ b = 675 ∨ p ^ a * q ^ b = 1125 := by
  constructor
  · intro h
    obtain ⟨rfl, rfl | rfl⟩ := odd_reduce hp hq hp2 hpq ha hb h
    · rcases only_3_5 ha hb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · exact absurd h (no_3_7 ha hb)
  · obtain ⟨h1, h2, h3, h4⟩ := odd_witnesses
    rintro (h | h | h | h) <;> rw [h]
    · exact h1.isHybrid
    · exact h2.isHybrid
    · exact h3.isHybrid
    · exact h4.isHybrid

/-! ## Part (b): `n = 2^k p` -/

/-- Family A: `d₁ = 2^a`, `d₂ = 2^b`, `p = (2^(k+1) - 1) - 2^a + 2^b`. -/
def FamA (k p : ℕ) : Prop :=
  ∃ a b, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧ a ≠ b ∧ p + 2 ^ a + 1 = 2 ^ (k + 1) + 2 ^ b

/-- Family B: `d₁ = 2^a p`, `d₂ = 2^b`, `p (2^a + 1) = (2^(k+1) - 1) + 2^b`. -/
def FamB (k p : ℕ) : Prop :=
  ∃ a b, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧ p * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + 2 ^ b

/-- Family C: `d₁ = 2^a p`, `d₂ = 2^b p`, `p (2^a - 2^b + 1) = 2^(k+1) - 1`. -/
def FamC (k p : ℕ) : Prop :=
  ∃ a b, 1 ≤ b ∧ b < a ∧ a ≤ k ∧ p * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + p * 2 ^ b

/-- For `m = 1` the σ-equation is `d₂ - d₁ = p + 1 - 2^(k+1)`. -/
lemma key1 {p k d₁ d₂ : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ((σ 1 (2 ^ k * p) : ℕ) : ℤ) = 2 * ((2 ^ k * p : ℕ) : ℤ) + d₁ - d₂ ↔
      (d₂ : ℤ) + 2 ^ (k + 1) = d₁ + p + 1 := by
  have h := key_iff (k := k) (m := 1) (d₁ := d₁) (d₂ := d₂) hp hodd
  rw [pow_one, pow_one] at h
  rw [h]
  have hp1 : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  constructor
  · intro h
    apply mul_left_cancel₀ hp1
    linear_combination h
  · intro h
    linear_combination ((p : ℤ) - 1) * h

lemma pow_parity (a : ℕ) : (a = 0 ∧ 2 ^ a = 1) ∨ (1 ≤ a ∧ 2 ^ a % 2 = 0) := by
  cases a with
  | zero => simp
  | succ a => right; exact ⟨by omega, by rw [pow_succ]; omega⟩

/-- **Part (b).** For an odd prime `p` and `k ≥ 1`, the number `2^k p` is hybrid iff `(k, p)` lies
in one of the three families. -/
theorem k1_complete {k p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    IsHybrid (2 ^ k * p) ↔ FamA k p ∨ FamB k p ∨ FamC k p := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hK : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  constructor
  · rintro ⟨d₁, d₂, h₁, h₂, hne, hσ⟩
    have E := (key1 hp hodd).1 hσ
    have E' : d₂ + 2 ^ (k + 1) = d₁ + p + 1 := by exact_mod_cast E
    obtain ⟨a, ha, i, hi, rfl⟩ := dvd_form (m := 1) hp (by simpa using h₁)
    obtain ⟨b, hb, j, hj, rfl⟩ := dvd_form (m := 1) hp (by simpa using h₂)
    have h2a : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) ha
    have h2b : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hb
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    interval_cases i <;> interval_cases j <;> simp only [pow_zero, pow_one, mul_one] at E' hne
    · -- d₁ = 2^a, d₂ = 2^b
      left
      have hab : a ≠ b := by rintro rfl; exact hne rfl
      rcases pow_parity a with ⟨a0, ea⟩ | ⟨a1, ea⟩ <;> rcases pow_parity b with ⟨b0, eb⟩ | ⟨b1, eb⟩
      · omega
      · omega
      · omega
      · exact ⟨a, b, a1, ha, b1, hb, hab, by omega⟩
    · -- d₁ = 2^a, d₂ = 2^b p: impossible
      exfalso
      have : p ≤ 2 ^ b * p := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · -- d₁ = 2^a p, d₂ = 2^b
      right; left
      rcases pow_parity a with ⟨a0, ea⟩ | ⟨a1, ea⟩ <;> rcases pow_parity b with ⟨b0, eb⟩ | ⟨b1, eb⟩
      · -- p = 2^k
        exfalso
        rw [ea, eb, one_mul] at E'
        have hpk : p = 2 ^ k := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
          (hpk ▸ dvd_pow_self 2 (by omega))
        omega
      · rw [ea, one_mul] at E'; omega
      · have h3 : 2 ^ a * p % 2 = 0 := by rw [Nat.mul_mod, ea]; simp
        omega
      · exact ⟨a, b, a1, ha, b1, hb, by linarith⟩
    · -- d₁ = 2^a p, d₂ = 2^b p
      right; right
      have hab : a ≠ b := by rintro rfl; exact hne rfl
      have hba : b < a := by
        by_contra hc
        have h3 : 2 ^ a * 2 ≤ 2 ^ b := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ a * p * 2 ≤ 2 ^ b * p := by nlinarith
        have h5 : p ≤ 2 ^ a * p := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hb1 : 1 ≤ b := by
        rcases pow_parity b with ⟨b0, eb⟩ | ⟨b1, -⟩
        · exfalso
          rcases pow_parity a with ⟨a0, -⟩ | ⟨a1, ea⟩
          · omega
          · have h3 : 2 ^ a * p % 2 = 0 := by rw [Nat.mul_mod, ea]; simp
            rw [eb, one_mul] at E'
            omega
        · exact b1
      exact ⟨a, b, hb1, hba, ha, by linarith⟩
  · rintro (⟨a, b, -, ha, -, hb, hab, h⟩ | ⟨a, b, a1, ha, -, hb, h⟩ | ⟨a, b, -, hba, ha, h⟩)
    · refine ⟨2 ^ a, 2 ^ b, (pow_dvd_pow 2 ha).mul_right _, (pow_dvd_pow 2 hb).mul_right _,
        fun h => hab (Nat.pow_right_injective le_rfl h), (key1 hp hodd).2 ?_⟩
      have h' : (p : ℤ) + 2 ^ a + 1 = 2 ^ (k + 1) + 2 ^ b := by exact_mod_cast h
      push_cast; linarith
    · refine ⟨2 ^ a * p, 2 ^ b, Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha) _,
        (pow_dvd_pow 2 hb).mul_right _, ?_, (key1 hp hodd).2 ?_⟩
      · intro h
        have hd : p ∣ 2 ^ b := h ▸ Dvd.intro_left _ rfl
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd))
      · have h' : (p : ℤ) * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + 2 ^ b := by exact_mod_cast h
        push_cast; linarith
    · refine ⟨2 ^ a * p, 2 ^ b * p, Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha) _,
        Nat.mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) _, ?_, (key1 hp hodd).2 ?_⟩
      · intro h
        have := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hp.pos h)
        omega
      · have h' : (p : ℤ) * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + p * 2 ^ b := by exact_mod_cast h
        push_cast; linarith

/-- In family B the divisor `d₁ = 2^a p` is never `n` itself. -/
lemma famB_ne {k p a b : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) (b1 : 1 ≤ b) (hb : b ≤ k)
    (h : p * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + 2 ^ b) : a ≠ k := by
  rintro rfl
  have hK : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  have h2b : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hk
  -- p (x+1) = 2x + y - 1 with x = 2^a, y = 2^b
  have hp2 : p < 3 := by
    by_contra hc
    have : 3 * (2 ^ a + 1) ≤ p * (2 ^ a + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
  · interval_cases p <;> omega
  · have h4 : 4 ∣ 2 ^ b := by simpa using pow_dvd_pow 2 hb2
    have h5 : 4 ∣ 2 ^ a := by simpa using pow_dvd_pow 2 (hb2.trans hb)
    interval_cases p <;> omega

/-- In family C the divisor `d₁ = 2^a p` is `n` itself only for `n = 24`. -/
lemma famC_eq {k p b : ℕ} (hp3 : 3 ≤ p) (b1 : 1 ≤ b) (hb : b < k)
    (h : p * (2 ^ k + 1) + 1 = 2 ^ (k + 1) + p * 2 ^ b) : k = 3 ∧ p = 3 := by
  have hK : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2b : 2 * 2 ^ b ≤ 2 ^ k := by
    calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hb
  have hp4 : p < 4 := by
    by_contra hc
    have h1 : (4 : ℤ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
    zify at h h2b hK
    have h2 : (0 : ℤ) ≤ 2 ^ k + 1 - 2 ^ b := by
      have : (0 : ℤ) < 2 ^ b := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : (p : ℤ) * (2 ^ k + 1 - 2 ^ b) = p * (2 ^ k + 1) - p * 2 ^ b := by ring
    linarith
  obtain rfl : p = 3 := by omega
  refine ⟨?_, rfl⟩
  -- 2^k + 4 = 3 * 2^b
  have h1 : 2 ^ k + 4 = 3 * 2 ^ b := by omega
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
  · have : 0 < 2 ^ k := by positivity
    omega
  · have h8 : 2 ^ k = 2 ^ 3 := by omega
    exact Nat.pow_right_injective le_rfl h8
  · have h8 : 8 ∣ 2 ^ b := by simpa using pow_dvd_pow 2 hb3
    have h8' : 8 ∣ 2 ^ k := by simpa using pow_dvd_pow 2 (by omega : 3 ≤ k)
    omega

/-! ## Everything together -/

/-- A number with exactly two prime factors is `p^a q^b` with `p < q`, `a, b ≥ 1`. -/
lemma two_prime_form {n : ℕ} (h : n.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 1 ≤ a ∧ 1 ≤ b ∧ n = p ^ a * q ^ b := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.1 h
  have hpm : p ∈ n.primeFactors := by rw [hS]; simp
  have hqm : q ∈ n.primeFactors := by rw [hS]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have ha : 1 ≤ n.factorization p :=
    (hp.dvd_iff_one_le_factorization hn).1 (Nat.dvd_of_mem_primeFactors hpm)
  have hb : 1 ≤ n.factorization q :=
    (hq.dvd_iff_one_le_factorization hn).1 (Nat.dvd_of_mem_primeFactors hqm)
  have hprod : n = p ^ n.factorization p * q ^ n.factorization q := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, hS, Finset.prod_pair hpq]
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ⟨p, q, _, _, hp, hq, h, ha, hb, hprod⟩
  · exact ⟨q, p, _, _, hq, hp, h, hb, ha, by rw [mul_comm]; exact hprod⟩

/-- The full list of hybrid numbers with exactly two distinct prime factors (`n` itself allowed). -/
def TwoPrimeList (n : ℕ) : Prop :=
  (n = 45 ∨ n = 135 ∨ n = 675 ∨ n = 1125) ∨
  (n = 54 ∨ n = 864) ∨
  (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p + 1 = 2 ^ (k + 1) ∧ n = 2 ^ k * p ^ 2) ∨
  (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ≠ 2 ∧ (FamA k p ∨ FamB k p ∨ FamC k p) ∧ n = 2 ^ k * p)

/-- **Main theorem, definition (i): any divisors `d₁ ≠ d₂` of `n`, `n` itself allowed.** A number with exactly two distinct prime factors is hybrid iff it is on the
list. -/
theorem two_prime_complete {n : ℕ} (hn : n.primeFactors.card = 2) :
    IsHybrid n ↔ TwoPrimeList n := by
  constructor
  · intro h
    obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, rfl⟩ := two_prime_form hn
    by_cases hp2 : p = 2
    · subst hp2
      have hq2 : q ≠ 2 := by omega
      rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
      · rw [pow_one] at h ⊢
        exact Or.inr (Or.inr (Or.inr ⟨a, q, ha, hq, hq2, (k1_complete hq hq2 ha).1 h, rfl⟩))
      · rcases (hybrid_complete hq hq2 ha hb2).1 h with ⟨rfl, h1⟩ | ⟨rfl, rfl, rfl | rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, q, ha, hq, h1, rfl⟩))
        · exact Or.inr (Or.inl (Or.inl (by norm_num)))
        · exact Or.inr (Or.inl (Or.inr (by norm_num)))
    · exact Or.inl ((odd_complete hp hq hp2 hpq ha hb).1 h)
  · obtain ⟨h1, h2, h3, h4⟩ := odd_witnesses
    rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨k, p, hk, hp, h, rfl⟩ | ⟨k, p, hk, hp, hp2, h, rfl⟩)
    · exact h1.isHybrid
    · exact h2.isHybrid
    · exact h3.isHybrid
    · exact h4.isHybrid
    · exact (hybrid_complete (p := 3) (k := 1) (m := 3) Nat.prime_three (by norm_num) le_rfl
        (by norm_num)).2 (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
    · exact (hybrid_complete (p := 3) (k := 5) (m := 3) Nat.prime_three (by norm_num) (by norm_num)
        (by norm_num)).2 (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
    · have hp2 : p ≠ 2 := by
        rintro rfl
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      exact (hybrid_complete hp hp2 hk le_rfl).2 (Or.inl ⟨rfl, h⟩)
    · exact (k1_complete hp hp2 hk).2 h

/-- The σ-equation for `n = 24` and `n = 864` has no solution in proper divisors. -/
lemma not_proper_24_864 : ¬ IsHybridProper 24 ∧ ¬ IsHybridProper 864 := by
  have fin24 : ∀ d₁ ∈ Nat.properDivisors 24, ∀ d₂ ∈ Nat.properDivisors 24,
      60 + d₂ ≠ 48 + d₁ := by decide +kernel
  have fin864 : ∀ d₁ ∈ Nat.properDivisors 864, ∀ d₂ ∈ Nat.properDivisors 864,
      2520 + d₂ ≠ 1728 + d₁ := by decide +kernel
  have s24 : σ 1 24 = 60 := by decide +kernel
  have s864 : σ 1 864 = 2520 := by decide +kernel
  constructor
  · rintro ⟨d₁, d₂, h₁, h₂, n₁, n₂, -, h⟩
    rw [s24] at h
    exact fin24 d₁ (Nat.mem_properDivisors.2 ⟨h₁, lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) h₁) n₁⟩)
      d₂ (Nat.mem_properDivisors.2 ⟨h₂, lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) h₂) n₂⟩)
      (by push_cast at h; omega)
  · rintro ⟨d₁, d₂, h₁, h₂, n₁, n₂, -, h⟩
    rw [s864] at h
    exact fin864 d₁ (Nat.mem_properDivisors.2 ⟨h₁, lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) h₁) n₁⟩)
      d₂ (Nat.mem_properDivisors.2 ⟨h₂, lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) h₂) n₂⟩)
      (by push_cast at h; omega)

/-- Family C with `a < k`, so that `d₁ = 2^a p` is smaller than `n`. -/
def FamC' (k p : ℕ) : Prop :=
  ∃ a b, 1 ≤ b ∧ b < a ∧ a < k ∧ p * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + p * 2 ^ b

/-- **Part (b), proper divisors.** With `d₁, d₂ < n` the only change is `a < k` in family C.
This removes exactly `n = 24`. -/
theorem k1_complete_proper {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    IsHybridProper (2 ^ k * p) ↔ FamA k p ∨ FamB k p ∨ FamC' k p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  constructor
  · intro h
    rcases (k1_complete hp hp2 hk).1 h.isHybrid with h1 | h1 | ⟨a, b, b1, hba, ha, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · rcases (by omega : a < k ∨ a = k) with h2 | rfl
      · exact Or.inr (Or.inr ⟨a, b, b1, hba, h2, h1⟩)
      · exfalso
        obtain ⟨rfl, rfl⟩ := famC_eq hp3 b1 hba h1
        exact not_proper_24_864.1 h
  · intro h
    have h2k : 0 < 2 ^ k := by positivity
    have small : ∀ c ≤ k, 2 ^ c ≠ 2 ^ k * p := by
      intro c hc he
      have h1 : 2 ^ c ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
      nlinarith
    have big : ∀ c, c ≠ k → 2 ^ c * p ≠ 2 ^ k * p := by
      intro c hc he
      exact hc (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hp.pos he))
    rcases h with ⟨a, b, -, ha, -, hb, hab, h⟩ | ⟨a, b, a1, ha, b1, hb, h⟩ | ⟨a, b, b1, hba, ha, h⟩
    · refine ⟨2 ^ a, 2 ^ b, (pow_dvd_pow 2 ha).mul_right _, (pow_dvd_pow 2 hb).mul_right _,
        small a ha, small b hb,
        fun h => hab (Nat.pow_right_injective le_rfl h), (key1 hp hp2).2 ?_⟩
      have h' : (p : ℤ) + 2 ^ a + 1 = 2 ^ (k + 1) + 2 ^ b := by exact_mod_cast h
      push_cast; linarith
    · refine ⟨2 ^ a * p, 2 ^ b, Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha) _,
        (pow_dvd_pow 2 hb).mul_right _, big a (famB_ne hk ha b1 hb h), small b hb, ?_,
        (key1 hp hp2).2 ?_⟩
      · intro h
        have hd : p ∣ 2 ^ b := h ▸ Dvd.intro_left _ rfl
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd))
      · have h' : (p : ℤ) * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + 2 ^ b := by exact_mod_cast h
        push_cast; linarith
    · refine ⟨2 ^ a * p, 2 ^ b * p, Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha.le) _,
        Nat.mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) _, big a (by omega), big b (by omega), ?_,
        (key1 hp hp2).2 ?_⟩
      · intro h
        have := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hp.pos h)
        omega
      · have h' : (p : ℤ) * (2 ^ a + 1) + 1 = 2 ^ (k + 1) + p * 2 ^ b := by exact_mod_cast h
        push_cast; linarith

/-- **`hybrid_complete` for proper divisors.** With `d₁, d₂ < n` and `m ≥ 2` only the Mersenne
family and `54` are left; `864` drops out. -/
theorem hybrid_complete_proper {p k m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k)
    (hm : 2 ≤ m) :
    IsHybridProper (2 ^ k * p ^ m) ↔
      (m = 2 ∧ p + 1 = 2 ^ (k + 1)) ∨ (p = 3 ∧ m = 3 ∧ k = 1) := by
  constructor
  · intro h
    rcases (hybrid_complete hp hodd hk hm).1 h.isHybrid with h1 | ⟨rfl, rfl, rfl | rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact absurd h not_proper_24_864.2
  · rintro (⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩)
    · -- Mersenne family: d₁ = 2p, d₂ = p
      have hpp := hp.two_le
      have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hlt : 2 * p < 2 ^ k * p ^ 2 := by
        calc 2 * p < 2 * p ^ 2 := by nlinarith
          _ ≤ 2 ^ k * p ^ 2 := Nat.mul_le_mul_right _ (by simpa using h2k)
      refine ⟨2 * p, p, ?_, ?_, by omega, by omega, by omega, (key_iff hp hodd).2 ?_⟩
      · exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_pow_self p (by norm_num))
      · exact (dvd_pow_self p (by norm_num)).mul_left _
      · have h' : (p : ℤ) + 1 = 2 ^ (k + 1) := by exact_mod_cast h
        rw [← h']; push_cast; ring
    · exact ⟨18, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by decide +kernel⟩

/-- The full list when `d₁, d₂` must both be smaller than `n`. -/
def TwoPrimeProperList (n : ℕ) : Prop :=
  (n = 45 ∨ n = 135 ∨ n = 675 ∨ n = 1125) ∨
  n = 54 ∨
  (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p + 1 = 2 ^ (k + 1) ∧ n = 2 ^ k * p ^ 2) ∨
  (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ≠ 2 ∧ (FamA k p ∨ FamB k p ∨ FamC' k p) ∧ n = 2 ^ k * p)

/-- **Main theorem, definition (ii): `d₁, d₂` both smaller than `n`.** -/
theorem two_prime_complete_proper {n : ℕ} (hn : n.primeFactors.card = 2) :
    IsHybridProper n ↔ TwoPrimeProperList n := by
  constructor
  · intro h
    obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, rfl⟩ := two_prime_form hn
    by_cases hp2 : p = 2
    · subst hp2
      have hq2 : q ≠ 2 := by omega
      rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
      · rw [pow_one] at h ⊢
        exact Or.inr (Or.inr (Or.inr
          ⟨a, q, ha, hq, hq2, (k1_complete_proper hq hq2 ha).1 h, rfl⟩))
      · rcases (hybrid_complete_proper hq hq2 ha hb2).1 h with ⟨rfl, h1⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, q, ha, hq, h1, rfl⟩))
        · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inl ((odd_complete hp hq hp2 hpq ha hb).1 h.isHybrid)
  · obtain ⟨h1, h2, h3, h4⟩ := odd_witnesses
    rintro ((rfl | rfl | rfl | rfl) | rfl | ⟨k, p, hk, hp, h, rfl⟩ | ⟨k, p, hk, hp, hp2, h, rfl⟩)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact (hybrid_complete_proper (p := 3) (k := 1) (m := 3) Nat.prime_three (by norm_num) le_rfl
        (by norm_num)).2 (Or.inr ⟨rfl, rfl, rfl⟩)
    · have hp2 : p ≠ 2 := by
        rintro rfl
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      exact (hybrid_complete_proper hp hp2 hk le_rfl).2 (Or.inl ⟨rfl, h⟩)
    · exact (k1_complete_proper hp hp2 hk).2 h

/-- The two definitions differ only at `24` and `864`. -/
theorem two_prime_compare {n : ℕ} (hn : n.primeFactors.card = 2) :
    IsHybridProper n ↔ IsHybrid n ∧ n ≠ 24 ∧ n ≠ 864 := by
  constructor
  · intro h
    refine ⟨h.isHybrid, ?_, ?_⟩
    · rintro rfl; exact not_proper_24_864.1 h
    · rintro rfl; exact not_proper_24_864.2 h
  · rintro ⟨h, n24, n864⟩
    rw [two_prime_complete_proper hn]
    rcases (two_prime_complete hn).1 h with h1 | (h1 | h1) | h1 | ⟨k, p, hk, hp, hp2, h1, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact absurd h1 n864
    · exact Or.inr (Or.inr (Or.inl h1))
    · refine Or.inr (Or.inr (Or.inr ⟨k, p, hk, hp, hp2, ?_, rfl⟩))
      rcases h1 with h1 | h1 | ⟨a, b, b1, hba, ha, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · rcases (by omega : a < k ∨ a = k) with h2 | rfl
        · exact Or.inr (Or.inr ⟨a, b, b1, hba, h2, h1⟩)
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          obtain ⟨rfl, rfl⟩ := famC_eq hp3 b1 hba h1
          exact absurd (by norm_num) n24

/-! ## Sanity checks -/

-- Family A, k = 2, a = 2, b = 1: n = 20, σ(20) = 42 = 40 + 4 - 2
example : IsHybrid (2 ^ 2 * 5) := (k1_complete Nat.prime_five (by norm_num) (by norm_num)).2
  (Or.inl ⟨2, 1, by norm_num⟩)
-- Family B, k = 2, a = 1, b = 1: n = 12, σ(12) = 28 = 24 + 6 - 2
example : IsHybrid (2 ^ 2 * 3) := (k1_complete Nat.prime_three (by norm_num) (by norm_num)).2
  (Or.inr (Or.inl ⟨1, 1, by norm_num⟩))
-- Family C, k = 3, a = 2, b = 1: n = 40, σ(40) = 90 = 80 + 20 - 10
example : IsHybrid (2 ^ 3 * 5) := (k1_complete Nat.prime_five (by norm_num) (by norm_num)).2
  (Or.inr (Or.inr ⟨2, 1, by norm_num⟩))
-- n = 24 is hybrid only with d₁ = n: σ(24) = 60 = 48 + 24 - 12
example : IsHybrid 24 ∧ ¬ IsHybridProper 24 :=
  ⟨⟨24, 12, by norm_num, by norm_num, by norm_num, by decide +kernel⟩, not_proper_24_864.1⟩
-- n = 864 is hybrid only with d₁ = n: σ(864) = 2520 = 1728 + 864 - 72
example : IsHybrid 864 ∧ ¬ IsHybridProper 864 :=
  ⟨⟨864, 72, by norm_num, by norm_num, by norm_num, by decide +kernel⟩, not_proper_24_864.2⟩

#print axioms odd_reduce
#print axioms odd_complete
#print axioms k1_complete
#print axioms k1_complete_proper
#print axioms hybrid_complete_proper
#print axioms two_prime_complete
#print axioms two_prime_complete_proper
#print axioms two_prime_compare
