-- Prove2me | Theorems.hex_8c.hex_a7.Thm_QEC_Coding_TannerLiftedProduct_lpsWeightTwoPetersson_transfer
-- name    : QEC.Coding.TannerLiftedProduct.lpsWeightTwoPetersson_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T12:19:46.030975+00:00
-- url     : https://prove2.me/theorems/8ca7ca28-c01e-49d8-8233-48ed82301da4
-- title:
--   Tanner Lifted Product: lps Weight Two Petersson transfer
-- statement:
--   Positive-determinant weight-two slash covariance transfers one factor to the inverse matrix.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPeterssonDomainTransfer.lean#L41-L46
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPeterssonDomainTransfer.lean#L41-L46

import Definitions.hex_f1.hex_df.Def_QEC_Coding_ExpanderCodes_LPSModularFundamentalDomain
import Definitions.hex_02.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonTrace
import Definitions.hex_a0.hex_b3.Def_QEC_Coding_ExpanderCodes_LPSPeterssonDomainTransfer
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ENNReal Pointwise
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsWeightTwoPetersson_transfer (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ)
    (hA : 0 < A.det.val) (τ : ℍ) :
    petersson 2 (f ∣[(2 : ℤ)] A) g τ = petersson 2 f (g ∣[(2 : ℤ)] A⁻¹) (A • τ) := by sorry
