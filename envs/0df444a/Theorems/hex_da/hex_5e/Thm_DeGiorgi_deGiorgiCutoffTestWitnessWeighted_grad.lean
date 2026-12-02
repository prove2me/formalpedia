-- Prove2me | Theorems.hex_da.hex_5e.Thm_DeGiorgi_deGiorgiCutoffTestWitnessWeighted_grad
-- name    : DeGiorgi.deGiorgiCutoffTestWitnessWeighted_grad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:23.410398+00:00
-- url     : https://prove2.me/theorems/da5e65d3-4cfe-5d99-bbf7-9b435e89c2db
-- title:
--   De Giorgi: de Giorgi Cutoff Test Witness Weighted grad
-- statement:
--   The De Giorgi construction uses the de Giorgi Cutoff Test Witness Weighted grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L185-L201
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L185-L201

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgiCutoffTestWitnessWeighted_grad
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k C₀ C₁ : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (x : E) :
    (deGiorgiCutoffTestWitnessWeighted hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound).weakGrad x =
      η x ^ 2 • hw_trunc.weakGrad x +
        (2 * η x * positivePartSub u k x) • deGiorgiFderivVec η x := by sorry
