-- Prove2me | Theorems.hex_82.hex_29.Thm_norm_eval_circleMap_le_polynomialSupNorm_closedBall
-- name    : norm_eval_circleMap_le_polynomialSupNorm_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:02:43.5468+00:00
-- url     : https://prove2.me/theorems/82291b2d-363f-4f08-b0d6-b1e9a493c023
-- title:
--   norm eval circle Map le polynomial Sup Norm closed Ball: norm eval circle Map le polynomial Sup Norm closed Ball
-- statement:
--   On the circle `|z - c| = R` (with `0 ≤ R`), a polynomial is bounded by its sup-norm over the
--   closed disk `closedBall c R`.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/CircleSymmetrized.lean#L56-L61
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/CircleSymmetrized.lean#L56-L61

import Definitions.hex_b2.hex_68.Def_Operator_Crouzeix_CircleKernel
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_0d.hex_d6.Def_Operator_Crouzeix_VonNeumann
import Definitions.hex_f3.hex_5e.Def_Operator_Crouzeix_CircleCauchy
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_03.hex_b8.Def_Operator_Crouzeix_CircleProduct
import Definitions.hex_75.hex_74.Def_Operator_Crouzeix_Palencia
import Definitions.hex_8b.hex_e8.Def_Operator_Crouzeix_CircleAuxiliary
import Definitions.hex_c6.hex_81.Def_Operator_Crouzeix_CircleSymmetrized
set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem norm_eval_circleMap_le_polynomialSupNorm_closedBall (p : ℂ[X]) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (t : ℝ) :
    ‖p.eval (circleMap c R t)‖ ≤ polynomialSupNorm p (Metric.closedBall c R) := by sorry
