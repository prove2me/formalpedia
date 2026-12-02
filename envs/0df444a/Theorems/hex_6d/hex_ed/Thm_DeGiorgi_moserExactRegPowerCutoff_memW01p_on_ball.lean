-- Prove2me | Theorems.hex_6d.hex_ed.Thm_DeGiorgi_moserExactRegPowerCutoff_memW01p_on_ball
-- name    : DeGiorgi.moserExactRegPowerCutoff_memW01p_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:20.41+00:00
-- url     : https://prove2.me/theorems/6deda493-c4fd-5c91-b6ff-baa633e69bc3
-- title:
--   De Giorgi: moser Exact Reg Power Cutoff mem W01p on ball
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Power Cutoff mem W01p on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L274-L300
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L274-L300

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPowerCutoff_memW01p_on_ball
    {u η : E → ℝ} {ρ ε N p Cη : ℝ}
    (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ) :
    MemW01p 2 (moserExactRegPowerCutoff η u ε N p) (Metric.ball (0 : E) ρ) := by sorry
