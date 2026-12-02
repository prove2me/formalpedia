-- Prove2me | Theorems.hex_d8.hex_ed.Thm_DeGiorgi_fderiv_unitBallExtension_eq_of_mem_ball
-- name    : DeGiorgi.fderiv_unitBallExtension_eq_of_mem_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:05:39.944037+00:00
-- url     : https://prove2.me/theorems/d8eda391-49dc-53a3-8fa1-e5732d359d42
-- title:
--   De Giorgi: fderiv unit Ball Extension eq of mem ball
-- statement:
--   The De Giorgi construction uses the fderiv unit Ball Extension eq of mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L490-L495
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L490-L495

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

theorem DeGiorgi.fderiv_unitBallExtension_eq_of_mem_ball
    {u : E → ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    fderiv ℝ (unitBallExtension (d := d) u) x = fderiv ℝ u x := by sorry
