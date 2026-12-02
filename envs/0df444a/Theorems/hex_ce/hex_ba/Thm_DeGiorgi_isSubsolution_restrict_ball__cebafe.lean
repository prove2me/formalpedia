-- Prove2me | Theorems.hex_ce.hex_ba.Thm_DeGiorgi_isSubsolution_restrict_ball__cebafe
-- name    : DeGiorgi.isSubsolution_restrict_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:49.495253+00:00
-- url     : https://prove2.me/theorems/cebafe8d-6caf-52af-961a-4b3add7d5373
-- title:
--   De Giorgi: is Subsolution restrict ball
-- statement:
--   The De Giorgi construction uses the is Subsolution restrict ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L288-L320
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L288-L320

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.isSubsolution_restrict_ball
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSubsolution A u) :
    IsSubsolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by sorry
