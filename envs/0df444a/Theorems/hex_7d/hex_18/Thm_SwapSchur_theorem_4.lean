-- Prove2me | Theorems.hex_7d.hex_18.Thm_SwapSchur_theorem_4
-- name    : SwapSchur.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:10.502614+00:00
-- url     : https://prove2.me/theorems/7d18bcd6-9192-5851-96f0-4d72832bf82a
-- title:
--   Theorem 4: Pr(Σ Z_i > 2Σ 1/p_i + (2/p∗) ln(1/ϵ)) ≤ ϵ for independent geometric variables
-- statement:
--   Let $Z_1,\dots,Z_k$ ($k\ge1$) be independent geometric random variables with success parameters $p_1,\dots,p_k\in(0,1]$, $\Pr(Z_i=t)=(1-p_i)^{t-1}p_i$ for $t=1,2,\dots$ Let $T^*=\sum_i1/p_i$ and $p^*=\min_ip_i$. Then for every $0<\epsilon<1$, $\Pr\big(\sum_iZ_i>2T^*+\frac2{p^*}\ln\frac1\epsilon\big)\le\epsilon$.
--
--   Differences from the source:
--   - reading: "geometric random variables with success parameters p_i" → number of trials up to and including the first success: μ(Z_i = t) = (1 − p_i)^{t−1} p_i for t ≥ 1, 0 for t = 0; reason: (G10) uses E[Z_i] = 1/p_i and Appendix E takes Z ∈ {1, 2, …}; Mathlib's geometric law counts failures from 0
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Theorem 4, p. 47

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace SwapSchur

/-- **Theorem 4**, arXiv:2610.02103v1, p. 47. Let `Z_1, …, Z_k` (`k ≥ 1`) be independent geometric
random variables with success parameters `p_1, …, p_k ∈ (0, 1]` (number of trials up to and
including the first success: `Pr(Z_i = t) = (1 − p_i)^{t−1} p_i` for `t ≥ 1`). With
`T∗ = Σ_i 1/p_i` and `p∗ = min_i p_i`, for every `0 < ϵ < 1`,
`Pr(Σ_i Z_i > 2T∗ + (2/p∗) ln(1/ϵ)) ≤ ϵ`. -/
theorem theorem_4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (Z : Fin k → Ω → ℕ) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hgeom : ∀ i (t : ℕ), μ {ω | Z i ω = t} =
      if 1 ≤ t then ENNReal.ofReal ((1 - p i) ^ (t - 1) * p i) else 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ {ω | 2 * (∑ i, 1 / p i) +
        (2 / Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p) * Real.log (1 / ε) <
          ∑ i, (Z i ω : ℝ)} ≤ ENNReal.ofReal ε := by sorry

end SwapSchur
