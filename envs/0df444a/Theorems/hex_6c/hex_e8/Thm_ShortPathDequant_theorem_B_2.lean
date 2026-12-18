-- Prove2me | Theorems.hex_6c.hex_e8.Thm_ShortPathDequant_theorem_B_2
-- name    : ShortPathDequant.theorem_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:39.400651+00:00
-- url     : https://prove2.me/theorems/6ce81f11-f876-53df-be43-da30316af79d
-- title:
--   Unknown optimum in the given-$(\gamma,\eta)$ regime: success $\ge9/10$
-- statement:
--   Fix $k\ge1$, $\eta\in(0,1)$ and $\gamma>0$, and assume $|T_\eta|\le2^{(1-\gamma)n}$ with $T_\eta=\{x:H(x)\le(1-\eta)H_{\min}\}$. For all sufficiently large $n$ there is a randomized algorithm that is not given $H_{\min}$, outputs an optimum assignment with probability at least $9/10$, and runs in time
--   $$2^{(1-\min\{\gamma,h(q_\eta)\})n+o(n)}.$$
--   The algorithm is the ranking algorithm of Theorem B.1 with Hamming-ball regions $B(x,r^{\mathrm{ns}}_\eta)$. Its sample size $N(n)$ and retention cap $K(n)\le N(n)$ depend only on $n,k,\eta,\gamma$. Success holds for any tie-breaking, and the time bound holds on every run.
--
--   Theorem 4.1's exponent therefore survives without knowledge of the optimum value.
--
--   Differences from the source:
--   - encoding: there is a randomized algorithm (H_min unknown) → the ranking algorithm of Theorem B.1 with balls B(x, r^ns_η) and sample sizes N(n), K(n) ≤ N(n) depending only on n (for fixed k, η, γ), with its step count; reason: the proof's algorithm is the witness; it reads H only through evaluations
--   - encoding: o(n) / for all sufficiently large n → a function g with g(n)/n → 0 and a threshold n₀, both chosen before n and the instance (depending only on k, η and γ); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
--   - encoding: a MAX-Ek-LIN2 instance → a homogeneous degree-k objective H (HomogPoly n k); reason: Section 4.1 identifies a MAX-Ek-LIN2 instance with its centered homogeneous objective
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem B.2, p. 35 (PDF 37)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem B.2** (Removing the known-optimum assumption in the given-`(γ, η)` regime),
arXiv:2604.12131v1, p. 35 (PDF 37).

Fix `k ≥ 1`, `η ∈ (0, 1)` and `γ > 0`. There are sample sizes `N(n)` and retention caps
`K(n) ≤ N(n)` (depending only on `n`, `k`, `η`, `γ`, not on the instance or `H_min`), `f = o(n)`
and `n₀` such that for all `n ≥ n₀` and every homogeneous degree-`k` objective `H` on `{−1, 1}^n`
with `|T_η| ≤ 2^{(1−γ)n}`, the ranking algorithm of Theorem B.1 (sample `N(n)` uniform points, keep
the `K(n)` of smallest `H`-value, ties broken arbitrarily, search `B(x, r^ns_η)` around each kept
point, output a point of minimum `H`-value among all examined points) outputs an optimum
assignment with probability at least `9/10` whatever the tie-breaking, and runs in at most
`2^{(1 − min{γ, h(q_η)})n + f(n)}` steps on every sample. -/
theorem theorem_B_2 (k : ℕ) (hk : 1 ≤ k) (η γ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hγ : 0 < γ) :
    ∃ (Ns Ks : ℕ → ℕ) (f : ℕ → ℝ), (∀ n, Ks n ≤ Ns n) ∧ IsLittleON f ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
        ((thresholdSet P.eval η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        (∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (Z : ℕ → Ω → Cube n), IsUniformSource Pr Z →
          (9 / 10 : ℝ) ≤ Pr.real {ω | ∀ R : Finset ℕ,
            IsKSmallest P.eval (fun j => Z j ω) (Ns n) (Ks n) R →
              rankOutputsOptimum P.eval (fun j => Z j ω) (Ns n)
                (fun x => ball x (rNs k n η)) R}) ∧
        ∀ (z : ℕ → Cube n) (R : Finset ℕ), IsKSmallest P.eval z (Ns n) (Ks n) R →
          (rankCost z (Ns n) (fun x => ball x (rNs k n η)) R : ℝ)
            ≤ 2 ^ ((1 - min γ (h (qEta k η))) * n + f n) := by sorry

end ShortPathDequant
