-- Prove2me | Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball
-- name    : DeGiorgi.IsSupersolution.restrict_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:53.971211+00:00
-- url     : https://prove2.me/theorems/71cb4911-1896-51a3-8848-c4f3a757fff2
-- title:
--   Is Supersolution: restrict ball
-- statement:
--   The Is Supersolution construction uses the restrict ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L482-L517
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L482-L517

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

theorem DeGiorgi.IsSupersolution.restrict_ball
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSupersolution A u) :
    IsSupersolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by sorry
