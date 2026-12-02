-- Prove2me | Theorems.hex_57.hex_09.Thm_DeGiorgi_ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere
-- name    : DeGiorgi.ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:05:33.296096+00:00
-- url     : https://prove2.me/theorems/57095ea1-5334-504c-8901-e10b8f13ca7e
-- title:
--   De Giorgi: ball zero two eq ball zero one union outer Shell union sphere
-- statement:
--   The De Giorgi construction uses the ball zero two eq ball zero one union outer Shell union sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L447-L468
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L447-L468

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

theorem DeGiorgi.ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere :
    Metric.ball (0 : E) 2 =
      Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d) ∪ Metric.sphere (0 : E) 1 := by sorry
