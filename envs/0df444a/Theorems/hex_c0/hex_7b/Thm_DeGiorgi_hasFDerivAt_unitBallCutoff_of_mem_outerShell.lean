-- Prove2me | Theorems.hex_c0.hex_7b.Thm_DeGiorgi_hasFDerivAt_unitBallCutoff_of_mem_outerShell
-- name    : DeGiorgi.hasFDerivAt_unitBallCutoff_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:02:55.695176+00:00
-- url     : https://prove2.me/theorems/c07b8554-b7db-5324-8a93-07da786fdaaa
-- title:
--   De Giorgi: has FDeriv At unit Ball Cutoff of mem outer Shell
-- statement:
--   The De Giorgi construction uses the has FDeriv At unit Ball Cutoff of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L332-L349
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L332-L349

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

theorem DeGiorgi.hasFDerivAt_unitBallCutoff_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    HasFDerivAt (unitBallCutoff (d := d)) (-(fderiv ℝ (fun y : E => ‖y‖) x)) x := by sorry
