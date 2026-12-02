-- Prove2me | Theorems.hex_d5.hex_9a.Thm_DeGiorgi_affine_map_restrict_ball_radius
-- name    : DeGiorgi.affine_map_restrict_ball_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:47.886157+00:00
-- url     : https://prove2.me/theorems/d59a6a41-ec2a-5c79-ae74-54408f09f477
-- title:
--   De Giorgi: affine map restrict ball radius
-- statement:
--   The De Giorgi construction uses the affine map restrict ball radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L355-L374
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L355-L374

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.affine_map_restrict_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ)) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball x₀ (R * ρ))) := by sorry
