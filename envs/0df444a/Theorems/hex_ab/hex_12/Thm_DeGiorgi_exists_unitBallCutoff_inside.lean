-- Prove2me | Theorems.hex_ab.hex_12.Thm_DeGiorgi_exists_unitBallCutoff_inside
-- name    : DeGiorgi.exists_unitBallCutoff_inside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:09.067697+00:00
-- url     : https://prove2.me/theorems/ab12de5a-a8cf-51fd-85e0-a7717d2dcd6a
-- title:
--   De Giorgi: exists unit Ball Cutoff inside
-- statement:
--   A cutoff equal to `1` on the unit ball and supported strictly inside `B(0, lam)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Dilation.lean#L55-L61
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Dilation.lean#L55-L61

import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling
import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.exists_unitBallCutoff_inside {lam : ℝ} (hlam : 1 < lam) :
    ∃ η : Cutoff (0 : E) 1 ((1 + lam) / 2),
      tsupport η.toFun ⊆ Metric.ball (0 : E) lam := by sorry
