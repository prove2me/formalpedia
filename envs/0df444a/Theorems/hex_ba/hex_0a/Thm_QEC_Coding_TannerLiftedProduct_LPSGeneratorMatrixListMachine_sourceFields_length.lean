-- Prove2me | Theorems.hex_ba.hex_0a.Thm_QEC_Coding_TannerLiftedProduct_LPSGeneratorMatrixListMachine_sourceFields_length
-- name    : QEC.Coding.TannerLiftedProduct.LPSGeneratorMatrixListMachine.sourceFields_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:33:36.412847+00:00
-- url     : https://prove2.me/theorems/ba0a88a8-99f1-494e-9078-d20bcf906084
-- title:
--   LPSGenerator Matrix List Machine: source Fields length
-- statement:
--   Actual finite instruction construction or proved invariant, whole execution, budget or source certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSGeneratorMatrixListMachine.lean#L200-L202
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSGeneratorMatrixListMachine.lean#L200-L202

import Definitions.hex_6a.hex_b4.Def_QEC_Coding_BitTuring_UnaryMatrixListQuery
import Definitions.hex_e7.hex_6b.Def_QEC_Coding_ExpanderCodes_LPSQuaternionMatrixMachine
import Definitions.hex_40.hex_24.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareCount
import Mathlib.Data.List.OfFn
import Definitions.hex_a3.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSGeneratorMatrixListMachine
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSGeneratorMatrixListMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic
open QEC.Coding.TannerLiftedProduct Turing StateTransition FieldProjection MatrixListQuery
open scoped MatrixGroups

theorem QEC.Coding.TannerLiftedProduct.LPSGeneratorMatrixListMachine.sourceFields_length {p:ℕ} (a:LPSResiduePrime p) :
    (listFields a (sourceDirections a.degreePrime a.degreeModFour)).length=4*(p+1) := by sorry
