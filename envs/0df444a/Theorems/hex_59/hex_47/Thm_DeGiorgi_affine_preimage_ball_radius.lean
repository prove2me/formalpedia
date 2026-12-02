-- Prove2me | Theorems.hex_59.hex_47.Thm_DeGiorgi_affine_preimage_ball_radius
-- name    : DeGiorgi.affine_preimage_ball_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:51.868124+00:00
-- url     : https://prove2.me/theorems/59473e5d-0597-5e83-af2c-f5ff05a0e461
-- title:
--   De Giorgi: affine preimage ball radius
-- statement:
--   The De Giorgi construction uses the affine preimage ball radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L323-L342
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L323-L342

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

theorem DeGiorgi.affine_preimage_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ) =
      Metric.ball (0 : E) ρ := by sorry
