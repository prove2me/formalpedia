-- Prove2me | Theorems.hex_7f.hex_76.Thm_DeGiorgi_moser_weighted_pointwise_core
-- name    : DeGiorgi.moser_weighted_pointwise_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:44.356157+00:00
-- url     : https://prove2.me/theorems/7f761559-4192-5faf-a645-c82c40b83623
-- title:
--   De Giorgi: moser weighted pointwise core
-- statement:
--   The De Giorgi construction uses the moser weighted pointwise core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L836-L889
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L836-L889

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_weighted_pointwise_core
    {Λ η ζ ψ ψd Q M : ℝ}
    (hΛ : 0 < Λ) (hψd : 0 < ψd)
    (hcoeff : |M| ^ 2 ≤ Λ * Q) :
    2 * η * |ψ| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * ψd * Q + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by sorry
