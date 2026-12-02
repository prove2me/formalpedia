-- Prove2me | Theorems.hex_64.hex_ce.Thm_DeGiorgi_abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell
-- name    : DeGiorgi.abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:15.248868+00:00
-- url     : https://prove2.me/theorems/64cefd69-1244-5500-a0bd-e790aeb46137
-- title:
--   De Giorgi: abs det fderiv inversion zero one le of mem inner Shell
-- statement:
--   The De Giorgi construction uses the abs det fderiv inversion zero one le of mem inner Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L192-L208
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L192-L208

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

theorem DeGiorgi.abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| ≤ (2 : ℝ) ^ (2 * d) := by sorry
