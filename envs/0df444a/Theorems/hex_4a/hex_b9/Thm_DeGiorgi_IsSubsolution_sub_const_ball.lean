-- Prove2me | Theorems.hex_4a.hex_b9.Thm_DeGiorgi_IsSubsolution_sub_const_ball
-- name    : DeGiorgi.IsSubsolution.sub_const_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:55.073475+00:00
-- url     : https://prove2.me/theorems/4ab909f7-3b0f-5fc3-9f95-ee3f79e6fc2d
-- title:
--   Is Subsolution: sub const ball
-- statement:
--   The Is Subsolution construction uses the sub const ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L528-L547
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L528-L547

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.IsSubsolution.sub_const_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsub : IsSubsolution A u) (k : ℝ) :
    IsSubsolution A (fun x => u x - k) := by sorry
