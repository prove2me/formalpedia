-- Prove2me | Theorems.hex_af.hex_a2.Thm_DeGiorgi_deGiorgi_cutoff_gradient_bound_of_weighted
-- name    : DeGiorgi.deGiorgi_cutoff_gradient_bound_of_weighted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:24.62593+00:00
-- url     : https://prove2.me/theorems/afa25656-7614-5c12-b1d5-fdbfda3f862c
-- title:
--   De Giorgi: de Giorgi cutoff gradient bound of weighted
-- statement:
--   The De Giorgi construction uses the de Giorgi cutoff gradient bound of weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L772-L977
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L772-L977

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_cutoff_gradient_bound_of_weighted
    {u η : E → ℝ} {x₀ : E} {s k Cη Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * Cw *
          ∫ x in Metric.ball x₀ s,
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume) :
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
      (8 * (Cw + 1) * Cη ^ 2) *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by sorry
