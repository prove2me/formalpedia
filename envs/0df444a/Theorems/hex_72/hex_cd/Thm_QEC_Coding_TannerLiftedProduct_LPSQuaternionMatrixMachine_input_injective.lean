-- Prove2me | Theorems.hex_72.hex_cd.Thm_QEC_Coding_TannerLiftedProduct_LPSQuaternionMatrixMachine_input_injective
-- name    : QEC.Coding.TannerLiftedProduct.LPSQuaternionMatrixMachine.input_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:12:22.845046+00:00
-- url     : https://prove2.me/theorems/72cdf179-15d3-411e-90b8-ff40e4cfafcf
-- title:
--   LPSQuaternion Matrix Machine: input injective
-- statement:
--   Actual finite program or proved selector, execution, budget or source certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSQuaternionMatrixMachine.lean#L113-L114
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSQuaternionMatrixMachine.lean#L113-L114

import Definitions.hex_ca.hex_0a.Def_QEC_Coding_BitTuring_UnaryQuaternionMatrix
import Definitions.hex_78.hex_dd.Def_QEC_Coding_ExpanderCodes_LPSQuaternionRecordMachine
import Definitions.hex_c9.hex_9b.Def_QEC_Coding_ExpanderCodes_LPSMatrixProductMachine
import Definitions.hex_e7.hex_6b.Def_QEC_Coding_ExpanderCodes_LPSQuaternionMatrixMachine
import Theorems.hex_67.hex_a5.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_input_injective
import Theorems.hex_8a.hex_2b.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularAdjugate_input_injective
import Theorems.hex_ff.hex_9e.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularDot_input_injective
import Theorems.hex_38.hex_7e.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularInverse_input_injective
import Theorems.hex_60.hex_20.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularMatrixProduct_input_injective
import Theorems.hex_05.hex_e7.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularNegation_input_injective
import Theorems.hex_91.hex_3d.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularProduct_input_injective
import Theorems.hex_81.hex_c9.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularSum_input_injective
import Theorems.hex_c7.hex_38.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ProductSearch_input_injective
import Theorems.hex_6d.hex_0c.Thm_QEC_Coding_BitTuring_UnaryArithmetic_QuaternionAssembly_input_injective
import Theorems.hex_0a.hex_c0.Thm_QEC_Coding_BitTuring_UnaryArithmetic_Remainder_input_injective
import Theorems.hex_06.hex_b8.Thm_QEC_Coding_BitTuring_UnaryArithmetic_SignedCoefficient_input_injective
import Theorems.hex_de.hex_f1.Thm_QEC_Coding_BitTuring_UnaryArithmetic_SquareRoot_input_injective
import Theorems.hex_95.hex_00.Thm_QEC_Coding_BitTuring_UnaryOutputEquality_input_injective
import Theorems.hex_f7.hex_aa.Thm_QEC_Coding_TannerLiftedProduct_LPSQuaternionRecordMachine_input_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSQuaternionMatrixMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open FieldProjection
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open scoped MatrixGroups

theorem QEC.Coding.TannerLiftedProduct.LPSQuaternionMatrixMachine.input_injective (p:ℕ) : Function.Injective (fun a:LPSResiduePrime p=>unary a.q) := by sorry
