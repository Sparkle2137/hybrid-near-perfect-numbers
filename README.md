# Hybrid near-perfect numbers with exactly two prime factors

**Author:** Ahmet Ertürk, with Claude (Anthropic). **Contact:** ahmet.erturk@ug.bilkent.edu.tr

A complete classification, with a Lean 4 / Mathlib proof and written proofs (PDF).

> Not peer reviewed. We do not know whether the result is new. The proofs and Lean code were produced largely with Claude (Anthropic); I chose the problem and directed the work.

## The question

Write σ(n) for the sum of all positive divisors of n. Call n **hybrid** if there are divisors d₁ ≠ d₂ of n with

    σ(n) = 2n + d₁ − d₂.

There are two natural readings, depending on whether n itself may be one of the divisors:

* **Definition I.** d₁ and d₂ are any divisors of n; d₁ = n or d₂ = n is allowed. This matches the definition of 2-near perfect numbers in arXiv:2508.06651, which allows n as an omitted divisor.
* **Definition II ("properly hybrid").** d₁ < n and d₂ < n.

This mixed "one divisor added, one removed" question is listed as future work in §6.4 of arXiv:2508.06651. This repository settles it for every n with exactly two distinct prime factors.

## Main results

For n = 2^k p, put M = 2^(k+1) − 1 and let 1 ≤ a, b ≤ k. The three families are

* **Family A:** a ≠ b and p = M − 2^a + 2^b.
* **Family B:** p(2^a + 1) = M + 2^b.
* **Family C:** a > b and p(2^a − 2^b + 1) = M.

**Theorem 1 (Definition I: d₁ or d₂ may equal n).** Let n have exactly two distinct prime factors. Then n is hybrid if and only if one of the following holds:

1. n ∈ {45, 135, 675, 1125};
2. n ∈ {54, 864};
3. n = 2^k p² with k ≥ 1 and p = 2^(k+1) − 1 prime;
4. n = 2^k p with k ≥ 1, p an odd prime, and (k, p) in Family A, B or C.

**Theorem 2 (Definition II: d₁, d₂ < n).** Let n have exactly two distinct prime factors. Then n is properly hybrid if and only if one of the following holds:

1. n ∈ {45, 135, 675, 1125};
2. n = 54;
3. n = 2^k p² with k ≥ 1 and p = 2^(k+1) − 1 prime;
4. n = 2^k p with k ≥ 1, p an odd prime, and (k, p) in Family A, in Family B, or in Family C with a < k.

**Corollary 3.** Among numbers with exactly two distinct prime factors, the two definitions differ at exactly two numbers:
σ(24) = 60 = 2·24 + 24 − 12 and σ(864) = 2520 = 2·864 + 864 − 72; in both cases d₁ = n is forced.

## Where each statement is in Lean

| Statement | Lean theorem | File |
|---|---|---|
| Definition I | `IsHybrid` | `HybridNearPerfect.lean` |
| Definition II | `IsHybridProper` | `TwoPrimeHybrid.lean` |
| Theorem 1 | `two_prime_complete` (list: `TwoPrimeList`) | `TwoPrimeHybrid.lean` |
| Theorem 2 | `two_prime_complete_proper` (list: `TwoPrimeProperList`) | `TwoPrimeHybrid.lean` |
| Corollary 3 | `two_prime_compare` | `TwoPrimeHybrid.lean` |
| Odd n = p^a q^b | `odd_complete`, `odd_reduce` | `TwoPrimeHybrid.lean` |
| n = 2^k p | `k1_complete`, `k1_complete_proper` (families `FamA`, `FamB`, `FamC`, `FamC'`) | `TwoPrimeHybrid.lean` |
| n = 2^k p^m, m ≥ 2 | `hybrid_complete`, `hybrid_complete_proper` | `HybridNearPerfect.lean`, `TwoPrimeHybrid.lean` |

"Exactly two distinct prime factors" is stated as `n.primeFactors.card = 2`. No `sorry`, no extra axioms and no `native_decide` are used. The finite checks use `decide +kernel`, which the Lean kernel checks.

## Written proofs

* `two-prime-hybrid-proofs.pdf` proves the odd case, the case n = 2^k p, and how the parts join. For n = 2^k p^m with m ≥ 2 (items 2 and 3 of the theorems) it only refers to the Lean theorem `hybrid_complete`.
* `hand-proof-m-ge-2.pdf` fills that gap: it proves the case n = 2^k p^m with m ≥ 2 for Definition I. It takes a shorter route than the Lean proof in two steps and was not itself translated into Lean. Its result is the same as `hybrid_complete`.

## Building

Requirements: [elan](https://github.com/leanprover/elan) (it installs the Lean version given in `lean-toolchain`, Lean 4.20.0). Mathlib is pinned to tag `v4.20.0` in `lakefile.toml` and `lake-manifest.json`.

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
cd hybrid-near-perfect-numbers
lake exe cache get   # downloads prebuilt Mathlib, so Mathlib is not compiled from source
lake build
```

The build prints `#print axioms` lines for the main theorems. Each should read

    depends on axioms: [propext, Classical.choice, Quot.sound]

These are Lean's three standard axioms. On a 2-core machine, compiling the two project files took about 10 minutes once Mathlib was in place.

## Source

R. Fearon, H. Foushee, B. Porosoff, A. Skula, J. Zelinsky, K. Zhang, *Complete characterization of 2-near perfect numbers with exactly 2 prime factors*, arXiv:2508.06651 (v3). https://arxiv.org/abs/2508.06651

## License

Apache License 2.0; see `LICENSE`.
