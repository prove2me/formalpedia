-- Prove2me | Theorems.hex_ce.hex_63.Thm_DeGiorgi_memW1pWitness_sub_const_unitBall_weakGrad
-- name    : DeGiorgi.memW1pWitness_sub_const_unitBall_weakGrad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:32:12.105233+00:00
-- url     : https://prove2.me/theorems/ce63f2c3-fc2e-53d5-89a8-1e3bd020da4a
-- title:
--   De Giorgi: mem W1p Witness sub const unit Ball weak Grad
-- statement:
--   The weak gradient of the subtracted witness equals the original weak
--   gradient.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L103-L108
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L103-L108

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.memW1pWitness_sub_const_unitBall_weakGrad
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) (c : ℝ) :
    (memW1pWitness_sub_const_unitBall hp hw c).weakGrad = hw.weakGrad := by sorry
