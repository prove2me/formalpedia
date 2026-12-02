-- Prove2me | Theorems.hex_b7.hex_59.Thm_DeGiorgi_inversion_image_unitBallOuterShell
-- name    : DeGiorgi.inversion_image_unitBallOuterShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:04:05.026137+00:00
-- url     : https://prove2.me/theorems/b759eb19-5886-58fc-ae51-6e02f2619a05
-- title:
--   De Giorgi: inversion image unit Ball Outer Shell
-- statement:
--   The De Giorgi construction uses the inversion image unit Ball Outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L96-L106
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L96-L106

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

theorem DeGiorgi.inversion_image_unitBallOuterShell :
    EuclideanGeometry.inversion (0 : E) 1 '' unitBallOuterShell (d := d) =
      unitBallInnerShell (d := d) := by sorry
