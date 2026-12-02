-- Prove2me | Theorems.hex_cd.hex_26.Thm_DeGiorgi_injOn_inversion_unitBallInnerShell
-- name    : DeGiorgi.injOn_inversion_unitBallInnerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:12.89518+00:00
-- url     : https://prove2.me/theorems/cd2682d5-4c1a-5055-864d-a32c1d856a8f
-- title:
--   De Giorgi: inj On inversion unit Ball Inner Shell
-- statement:
--   The De Giorgi construction uses the inj On inversion unit Ball Inner Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L127-L129
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L127-L129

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

theorem DeGiorgi.injOn_inversion_unitBallInnerShell :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) (unitBallInnerShell (d := d)) := by sorry
