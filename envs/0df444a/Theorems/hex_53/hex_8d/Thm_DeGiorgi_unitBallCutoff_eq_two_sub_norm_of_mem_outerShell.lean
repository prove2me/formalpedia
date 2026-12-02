-- Prove2me | Theorems.hex_53.hex_8d.Thm_DeGiorgi_unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
-- name    : DeGiorgi.unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:15.814482+00:00
-- url     : https://prove2.me/theorems/538d96fc-7879-54a3-966a-49d08afb11ef
-- title:
--   De Giorgi: unit Ball Cutoff eq two sub norm of mem outer Shell
-- statement:
--   The De Giorgi construction uses the unit Ball Cutoff eq two sub norm of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L271-L278
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L271-L278

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.unitBallCutoff_eq_two_sub_norm_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallCutoff (d := d) x = 2 - ‖x‖ := by sorry
