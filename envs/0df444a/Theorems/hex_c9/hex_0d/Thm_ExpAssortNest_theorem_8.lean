-- Prove2me | Theorems.hex_c9.hex_0d.Thm_ExpAssortNest_theorem_8
-- name    : ExpAssortNest.theorem_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:22:24.907227+00:00
-- url     : https://prove2.me/theorems/c90d9f82-5917-5243-a9a3-02c59950d7e9
-- title:
--   Theorem 8 — finite-sample guarantee for the boost-factor z-tests
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $\rho,\Delta,\delta\in(0,1)$, let $\phi$ be a Nested Logit model with outside option with $\phi(i,[n])\ge\rho$ for all $i\in[n]\cup\{0\}$, and suppose that for all $S\in F$ and $i,j\in S\cup\{0\}$ with $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$,
--   $$\Big|\frac{\phi(i,S)}{\phi(i,S)+\phi(j,S)}-\frac{\phi(i,[n])}{\phi(i,[n])+\phi(j,[n])}\Big|\ge\Delta.$$
--   If each $S\in F$ and the control $[n]$ is offered to $m\ge 3C^2\log(2K/\delta)/(\rho\Delta^2)$ customers, with $K=(|F|+1)(n+1+\binom{n+1}{2})$, then with probability at least $1-\delta$, for all $S\in F$ and $i,j\in S\cup\{0\}$: the empirical shares $\hat\phi(i,S),\hat\phi(j,S),\hat\phi(i,[n]),\hat\phi(j,[n])$ are positive and $|z(i\succ j,S)|\le 8\sqrt{3\log(2K/\delta)}$ iff $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)$.
--
--   Differences from the source:
--   - generalization: S the Section 3 design → any finite family F of assortments; reason: the proof (A.3) uses only the regularity φ(i,S) ≥ φ(i,[n]) of Nested Logit; F = design σ is the source's case
--   - encoding: C is an absolute numerical constant → ∃ C > 0 chosen before n, F, the model, ρ, Δ, δ and m; reason: the meaning of 'absolute constant'
--   - encoding: z(i ≻ j, S) of eq. (5), undefined when a denominator vanishes → the event also asserts φ̂(i,S), φ̂(j,S), φ̂(i,[n]), φ̂(j,[n]) > 0, so z is defined where the equivalence is claimed; reason: excludes only undefined cases; Lean's x/0 = 0 could otherwise satisfy the inequality spuriously
--   - encoding: m customers per assortment, i.i.d. choices, independent across assortments; S a set of assortments → sampleProb: product law over (experiment, customer) with experiments F (a Finset) and the control [n]; reason: Lean convention for the finite product probability; same law
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
--   - encoding: λ_N = 0 nests carry a nest-level preference weight v_N (positivity implicit: it is a preference weight) → field vNest_pos: v_N > 0 for nests with λ_N = 0; reason: only excludes v_N ≤ 0, for which φ(·,[n]) is not a probability or BF(i,S) divides by 0
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Theorem 8, pp. 16–17

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_15.hex_7c.Def_ExpAssortNest_FiniteSample

namespace ExpAssortNest

/-- **Theorem 8** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Theorem 8, pp. 16–17). Take constants `ρ, Δ, δ ∈ (0, 1)`
with `φ(i, [n]) ≥ ρ` for all `i ∈ [n] ∪ {0}` and, for all `S ∈ S` and `i, j ∈ S ∪ {0}` with
`BF(i, S) ≠ BF(j, S)`, `|φ(i,S)/(φ(i,S)+φ(j,S)) − φ(i,[n])/(φ(i,[n])+φ(j,[n]))| ≥ Δ`. If
`m ≥ 3C² log(2K/δ)/(ρΔ²)`, then with probability at least `1 − δ`, for all `S ∈ S` and
`i, j ∈ S ∪ {0}`, `|z(i ≻ j, S)| ≤ 8√(3 log(2K/δ))` iff `BF(i, S) = BF(j, S)`, where
`K = (|S| + 1)(n + 1 + C(n+1, 2))` and `C` is an absolute numerical constant.

**Formalization Note.**
* `C > 0` is chosen before everything else (`n`, the family, the model, `ρ, Δ, δ, m`).
* `S` is an arbitrary finite family `F` of assortments (the paper's is the Section 3 design);
  the model is any `NestedLogit n` with outside option.
* The probability is `sampleProb`: `m` i.i.d. choices from `φ(·, S)` for each `S ∈ F` and `m`
  from `φ(·, [n])` for the control, independent across assortments. `phiHatExp ω S x` is
  `φ̂(x, S)` and `phiHat ω none x` is `φ̂(x, [n])`.
* On the event, the four empirical frequencies entering `z(i ≻ j, S)` are also asserted to be
  positive, so `z` is defined (no division by zero) wherever the equivalence is claimed. -/
theorem theorem_8 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : NestedLogit n) (ρ Δ δ : ℝ) (m : ℕ),
        0 < ρ → ρ < 1 → 0 < Δ → Δ < 1 → 0 < δ → δ < 1 →
        (∀ x : Option (Fin n), ρ ≤ M.phi x Finset.univ) →
        (∀ S ∈ F, ∀ x y : Option (Fin n), AvailIn S x → AvailIn S y →
          M.bf S x ≠ M.bf S y →
            Δ ≤ |M.phi x S / (M.phi x S + M.phi y S) -
              M.phi x Finset.univ / (M.phi x Finset.univ + M.phi y Finset.univ)|) →
        3 * C ^ 2 * Real.log (2 * numEvents n F / δ) / (ρ * Δ ^ 2) ≤ (m : ℝ) →
        1 - δ ≤ sampleProb M F m (fun ω =>
          ∀ S ∈ F, ∀ x y : Option (Fin n), AvailIn S x → AvailIn S y →
            0 < phiHatExp ω S x ∧ 0 < phiHatExp ω S y ∧
            0 < phiHat ω none x ∧ 0 < phiHat ω none y ∧
            (|zStat m (phiHatExp ω S x) (phiHatExp ω S y) (phiHat ω none x)
                (phiHat ω none y)| ≤
                8 * Real.sqrt (3 * Real.log (2 * numEvents n F / δ)) ↔
              M.bf S x = M.bf S y)) := by sorry

end ExpAssortNest
