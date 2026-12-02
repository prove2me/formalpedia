-- Prove2me | Theorems.hex_8a.hex_29.Thm_DeGiorgi_injOn_inversion_unitBallOuterShell
-- name    : DeGiorgi.injOn_inversion_unitBallOuterShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:04:08.547543+00:00
-- url     : https://prove2.me/theorems/8a2947f0-16ef-5c88-b474-baf137b5092d
-- title:
--   De Giorgi: inj On inversion unit Ball Outer Shell
-- statement:
--   The De Giorgi construction uses the inj On inversion unit Ball Outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L122-L124
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L122-L124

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

theorem DeGiorgi.injOn_inversion_unitBallOuterShell :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) (unitBallOuterShell (d := d)) := by sorry
