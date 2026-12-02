-- Prove2me | Theorems.hex_4a.hex_b4.Thm_DeGiorgi_IsSubsolution_neg_ball
-- name    : DeGiorgi.IsSubsolution.neg_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:05.295808+00:00
-- url     : https://prove2.me/theorems/4ab49fb6-5c15-5510-b29f-ecb46c3f9b08
-- title:
--   Is Subsolution: neg ball
-- statement:
--   The Is Subsolution construction uses the neg ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L577-L596
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L577-L596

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

theorem DeGiorgi.IsSubsolution.neg_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    IsSupersolution A (fun x => -u x) := by sorry
