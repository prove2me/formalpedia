-- Prove2me | Theorems.hex_d3.hex_d7.Thm_QEC_Coding_TannerLiftedProduct_lpsWeightTwoSlashPetersson_right_integrable
-- name    : QEC.Coding.TannerLiftedProduct.lpsWeightTwoSlashPetersson_right_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T12:59:02.650723+00:00
-- url     : https://prove2.me/theorems/d3d70769-7e7f-4970-bd11-e5b2ca24e843
-- title:
--   Tanner Lifted Product: lps Weight Two Slash Petersson right integrable
-- statement:
--   Every actual right-factor slash integrand is absolutely integrable on the proved Gamma0 domain.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSHeckePeterssonIntegrals.lean#L122-L131
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSHeckePeterssonIntegrals.lean#L122-L131

import Definitions.hex_44.hex_bf.Def_QEC_Coding_ExpanderCodes_LPSGamma0PeterssonDomain
import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Definitions.hex_a0.hex_b3.Def_QEC_Coding_ExpanderCodes_LPSPeterssonDomainTransfer
import Definitions.hex_4d.hex_78.Def_QEC_Coding_ExpanderCodes_LPSHeckePeterssonIntegrals
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ENNReal Pointwise
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsWeightTwoSlashPetersson_right_integrable (N : ℕ) [NeZero N]
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val) :
    IntegrableOn (petersson 2 f (g ∣[(2:ℤ)] A)) (lpsGamma0PeterssonDomain N) volume := by sorry
