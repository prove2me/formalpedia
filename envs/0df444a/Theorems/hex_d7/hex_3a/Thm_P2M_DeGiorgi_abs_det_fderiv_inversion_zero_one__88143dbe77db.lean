-- Prove2me | Theorems.hex_d7.hex_3a.Thm_P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db
-- name    : P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:14.23134+00:00
-- url     : https://prove2.me/theorems/d73a522a-11b8-5584-9fd6-33fe8d90d853
-- title:
--   P2 M De Giorgi abs det fderiv inversion zero one  88143dbe77db: P2 M De Giorgi abs det fderiv inversion zero one  88143dbe77db
-- statement:
--   The P2 M De Giorgi abs det fderiv inversion zero one  88143dbe77db construction uses the P2 M De Giorgi abs det fderiv inversion zero one  88143dbe77db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L146-L182
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L146-L182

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

theorem P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E := by sorry

alias «DeGiorgi».«abs_det_fderiv_inversion_zero_one'» := P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db
