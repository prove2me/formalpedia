-- Prove2me | Theorems.hex_be.hex_89.Thm_UnstructuredDemand_case2_bias_corrected_limit
-- name    : UnstructuredDemand.case2_bias_corrected_limit
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:15.792959+00:00
-- url     : https://prove2.me/theorems/be896995-5a60-5d2b-abe8-c98f5a891710
-- title:
--   Proposition 5 — individual-choice bias-corrected normal limit
-- statement:
--   Under the Case 2 standing conditions and Assumption 3, if gammaHat-gamma0=o_p(n^(-1/4)), then sqrt(n)(kappaHat_bc-kappa0) ->d N(0,Vbc), where Vbc=Var(k_i(gamma0))+E[kDot_i(gamma0)]'H^(-1)E[kDot_i(gamma0)].
--
--   Differences from the source:
--   - encoding: (d_i, p_i, y_i) are independent across individuals; k_i and sigma_i are random functions of (p_i, y_i); sigma_0=1-sum_j sigma_j and d_i0=1-sum_j d_ij → observations (obsState_i, choice_i) are i.i.d. and measurable; k_i and sigma_i are fixed measurable functionals of obsState_i; choices and probabilities are vectors over Fin (J+1) with the outside option as the last coordinate, choices one-hot and probabilities summing to one on Gamma; (23) is the conditional-mean identity given obsState_i; reason: explicit rendering of the Section 6.2 / Section 3 standing setting (pp. 18-21, 38)
--   - reading: Assumption 3(ii) bounds V_i(.)^(-1) on N without stating positivity separately → choice probabilities (outside option included) are strictly positive on N almost surely; reason: V_i = diag(sigma_i) - sigma_i sigma_i is invertible exactly when all inside and outside probabilities are positive, so Assumption 3(ii) presupposes this on N
--   - encoding: ->d N(0, V) → stable convergence relative to the trivial sigma-algebra {empty, Omega} (scalar CDFs at continuity points; Cramer-Wold projections for vectors), with the limit specified by its characteristic function; reason: the paper defines convergence in distribution as this special case of its stable-convergence definition (p. 35)
--   - encoding: the source writes asymptotic sequences and their limit random variables → the sequence and limit live on one probability space; probabilities of events defined by the sequence are outer probabilities, so no measurability of the estimator is presupposed; reason: for measurable random variables this is literally the printed event probability
-- source:
--   arXiv:2601.05374v2, Proposition 5, p. 39 (PDF 40)

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open MeasureTheory

namespace UnstructuredDemand

/-- Proposition 5, arXiv:2601.05374v2, p. 39 (PDF 40): the individual-choice
correction is asymptotically normal with the exact variance (30). -/
theorem case2_bias_corrected_limit
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    ∃ Z : Ω → ℝ,
      InDistribution μ
        (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ)) Z ∧
      IsCenteredNormal μ Z (case2Variance E μ) := by sorry

end UnstructuredDemand
