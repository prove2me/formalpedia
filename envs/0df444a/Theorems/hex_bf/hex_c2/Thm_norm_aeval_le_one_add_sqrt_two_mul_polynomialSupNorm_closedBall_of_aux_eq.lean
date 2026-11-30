-- Prove2me | Theorems.hex_bf.hex_c2.Thm_norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq
-- name    : norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:01:55.459478+00:00
-- url     : https://prove2.me/theorems/bfc28552-459a-416d-a5b4-4fb3a97f887b
-- title:
--   norm aeval le one add sqrt two mul polynomial Sup Norm closed Ball of aux eq: norm aeval le one add sqrt two mul polynomial Sup Norm closed Ball of aux eq
-- statement:
--   **Disk-model Crouzeix–Palencia inequality**, given the value of the disk auxiliary operator:
--   if `‖A‖ < R` and the conjugate-polynomial auxiliary operator of `ball 0 R` equals
--   `star (p.eval 0) • 1`, then `‖p(A)‖ ≤ (1 + √2) * sup_{|z| ≤ R} ‖p(z)‖`.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/CircleSymmetrized.lean#L168-L177
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/CircleSymmetrized.lean#L168-L177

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

theorem norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq
    (A : E →L[ℂ] E) {R : ℝ} (hR : ‖A‖ < R) (p : ℂ[X])
    (hG : crouzeixPolynomialAuxiliaryOperator A
        (SmoothJordanDomain.ball 0 R ((norm_nonneg A).trans_lt hR)) p =
      star (p.eval 0) • (1 : E →L[ℂ] E)) :
    ‖aeval A p‖ ≤ (1 + Real.sqrt 2) * polynomialSupNorm p (Metric.closedBall (0 : ℂ) R) := by sorry
