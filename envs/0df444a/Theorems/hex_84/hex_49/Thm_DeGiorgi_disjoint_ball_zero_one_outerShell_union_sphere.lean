-- Prove2me | Theorems.hex_84.hex_49.Thm_DeGiorgi_disjoint_ball_zero_one_outerShell_union_sphere
-- name    : DeGiorgi.disjoint_ball_zero_one_outerShell_union_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:05:34.901498+00:00
-- url     : https://prove2.me/theorems/84494a64-811f-5ea3-a9b2-1c71845a909f
-- title:
--   De Giorgi: disjoint ball zero one outer Shell union sphere
-- statement:
--   The De Giorgi construction uses the disjoint ball zero one outer Shell union sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L479-L487
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L479-L487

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

theorem DeGiorgi.disjoint_ball_zero_one_outerShell_union_sphere :
    Disjoint (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) (Metric.sphere (0 : E) 1) := by sorry
