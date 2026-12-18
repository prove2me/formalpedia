-- Prove2me | Theorems.hex_87.hex_ef.Thm_UnstructuredDemand_case2_lm_parameter_distance
-- name    : UnstructuredDemand.case2_lm_parameter_distance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:10.040712+00:00
-- url     : https://prove2.me/theorems/87effd8e-f922-558f-ae50-31c66f7c492a
-- title:
--   Proposition 6 — Case 2 LM1 and composite-parameter distance bounds
-- statement:
--   Under the Case 2 standing conditions, Assumption 3 and gammaHat=gamma0+o_p(1), for every deterministic sequence C_n tending to infinity and every epsilon>0: wpa1 the exact two-sided comparison with factors (1+epsilon)/(1+2epsilon) and (1+2epsilon)/(1+epsilon) holds; wpa1 LM1<=C_n^2 implies the Euclidean bound (1+2epsilon)C_n/sqrt(lambda_min(H)); and gammaHat-gamma0=o_p(C_n/sqrt(n)) implies wpa1 LM1<=(1+epsilon)^2 C_n^2.
--
--   Differences from the source:
--   - generalization: Fix any sequence C_n increasing to infinity → every real sequence C_n with C_n -> infinity (monotonicity is not required); reason: specializes to every nondecreasing diverging sequence; the wpa1 qualifiers depend only on divergence
--   - encoding: (d_i, p_i, y_i) are independent across individuals; k_i and sigma_i are random functions of (p_i, y_i); sigma_0=1-sum_j sigma_j and d_i0=1-sum_j d_ij → observations (obsState_i, choice_i) are i.i.d. and measurable; k_i and sigma_i are fixed measurable functionals of obsState_i; choices and probabilities are vectors over Fin (J+1) with the outside option as the last coordinate, choices one-hot and probabilities summing to one on Gamma; (23) is the conditional-mean identity given obsState_i; reason: explicit rendering of the Section 6.2 / Section 3 standing setting (pp. 18-21, 38)
--   - reading: Assumption 3(ii) bounds V_i(.)^(-1) on N without stating positivity separately → choice probabilities (outside option included) are strictly positive on N almost surely; reason: V_i = diag(sigma_i) - sigma_i sigma_i is invertible exactly when all inside and outside probabilities are positive, so Assumption 3(ii) presupposes this on N
--   - encoding: each conclusion is qualified by wpa1 → the outer probability of the failure event tends to zero; reason: for measurable events this is probability tending to one; no measurability of the event is presupposed
-- source:
--   arXiv:2601.05374v2, Proposition 6, p. 40 (PDF 41)

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

/-- Proposition 6, arXiv:2601.05374v2, p. 40 (PDF 41): the individual-data
two-sided comparison, threshold implication, and rate converse. -/
theorem case2_lm_parameter_distance
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 2 * ε) * (Real.sqrt (case2LM1 E n w) - ε * C n) ≤
          ‖Matrix.mulVec (matrixSqrt (case2H E μ))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))‖ ∧
        ‖Matrix.mulVec (matrixSqrt (case2H E μ))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))‖ ≤
          (1 + 2 * ε) / (1 + ε) * (Real.sqrt (case2LM1 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case2LM1 E n w ≤ (C n) ^ 2 →
        ‖(Real.sqrt n) • (E.γHat n w - E.γ0)‖ ≤
          (1 + 2 * ε) * C n / Real.sqrt (minEigenvalue (case2H E μ))) ∧
      (StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
          (fun n ↦ C n / Real.sqrt n) →
        WithProbabilityOne μ (fun n w ↦
          case2LM1 E n w ≤ (1 + ε) ^ 2 * (C n) ^ 2)) := by sorry

end UnstructuredDemand
