-- Prove2me | Theorems.hex_bb.hex_68.Thm_DeGiorgi_aestronglyMeasurable_unitBallExtension_of_memLp
-- name    : DeGiorgi.aestronglyMeasurable_unitBallExtension_of_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:51.29604+00:00
-- url     : https://prove2.me/theorems/bb684f99-f4c8-5aa0-bc50-238bb299a1cc
-- title:
--   De Giorgi: aestrongly Measurable unit Ball Extension of mem Lp
-- statement:
--   AEStronglyMeasurable for unitBallExtension of rough u.
--   Uses measurable representative + ae_eq transfer.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension.lean#L26-L110
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension.lean#L26-L110

import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.aestronglyMeasurable_unitBallExtension_of_memLp
    {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict (Metric.ball (0 : E) 1))) :
    AEStronglyMeasurable (unitBallExtension (d := d) u) volume := by sorry
