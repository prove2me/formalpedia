-- Prove2me | Theorems.hex_5f.hex_a8.Thm_TimePriorityAuction_sec4_race_win_probability
-- name    : TimePriorityAuction.sec4_race_win_probability
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:44.187585+00:00
-- url     : https://prove2.me/theorems/5fa865b3-e5f3-5ea9-a8a1-ec11f8516187
-- title:
--   Section 4 — with independent Exp(k_j λ) arrival times, trader i is first with probability k_i / Σ_j k_j
-- statement:
--   Section 4 (arXiv:2512.10094v3, p. 14). Under independent exponentially distributed latency delays $X_j\sim\mathrm{Exp}(k_j\lambda)$ ($k_j,\lambda>0$), the win probability simplifies to $\Pr(X_i\le\min_{j\ne i}X_j)=k_i/(k_i+\sum_{j\ne i}k_j)$.
--
--   Differences from the source:
--   - encoding: X_i(k_i) ∼ Exp(k_i λ) with k_i ∈ R+ (p. 13) → every rate k_j λ > 0 (hypotheses 0 < k_j, 0 < λ), law expMeasure (k_j λ); reason: Exp(0) is not a probability distribution; the formula needs positive rates
--   - generalization: N ≥ 3 traders (standing, p. 9) → any number N of traders; reason: the identity holds for every N; N ≥ 3 is a special case
--   - encoding: Pr(X_i ≤ min_{j≠i} X_j) → P.real {ω | ∀ j ≠ i, X_i ω ≤ X_j ω}; reason: same event; ties have probability 0
-- source:
--   arXiv:2512.10094v3, Section 4 (exponential race win probability), p. 14

import Mathlib


set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TimePriorityAuction

/-- **Section 4, exponential race win probability** (arXiv:2512.10094v3, p. 14). If the arrival
times `X j` are independent with `X j ∼ Exp(k_j λ)`, all rates positive, then trader `i` is
first with probability `Pr(X_i ≤ min_{j ≠ i} X_j) = k_i / (k_i + ∑_{j ≠ i} k_j)`. -/
theorem sec4_race_win_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (k : Fin N → ℝ)
    (hk : ∀ j, 0 < k j) (X : Fin N → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hlaw : ∀ j, P.map (X j) = expMeasure (k j * lam)) (i : Fin N) :
    P.real {ω | ∀ j, j ≠ i → X i ω ≤ X j ω} =
      k i / (k i + ∑ j ∈ Finset.univ.erase i, k j) := by sorry

end TimePriorityAuction
