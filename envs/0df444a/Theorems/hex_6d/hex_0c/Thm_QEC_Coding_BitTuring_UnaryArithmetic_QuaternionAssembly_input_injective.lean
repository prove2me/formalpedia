-- Prove2me | Theorems.hex_6d.hex_0c.Thm_QEC_Coding_BitTuring_UnaryArithmetic_QuaternionAssembly_input_injective
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly.input_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T08:18:11.451974+00:00
-- url     : https://prove2.me/theorems/6d0cab89-bd63-4a78-bb3a-183311cddf36
-- title:
--   Quaternion Assembly: input injective
-- statement:
--   Actual finite program or proved selector, execution, budget or source certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryQuaternionMatrix.lean#L436-L447
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryQuaternionMatrix.lean#L436-L447

import Definitions.hex_17.hex_2d.Def_QEC_Coding_BitTuring_UnaryModularAdjugate
import Definitions.hex_3a.hex_66.Def_QEC_Coding_BitTuring_UnaryModularProduct
import Definitions.hex_d9.hex_58.Def_QEC_Coding_BitTuring_UnaryModularSum
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_fa.hex_eb.Def_QEC_Coding_BitTuring_UnaryInverseInput
import Definitions.hex_98.hex_70.Def_QEC_Coding_BitTuring_RetainedInput
import Definitions.hex_6f.hex_1a.Def_QEC_Coding_BitTuring_ModulusQuery
import Definitions.hex_4f.hex_24.Def_QEC_Coding_BitTuring_BitDelimiters
import Mathlib.Tactic.Linarith
import Definitions.hex_ca.hex_0a.Def_QEC_Coding_BitTuring_UnaryQuaternionMatrix
import Theorems.hex_67.hex_a5.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_input_injective
import Theorems.hex_8a.hex_2b.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularAdjugate_input_injective
import Theorems.hex_05.hex_e7.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularNegation_input_injective
import Theorems.hex_91.hex_3d.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularProduct_input_injective
import Theorems.hex_81.hex_c9.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularSum_input_injective
import Theorems.hex_0a.hex_c0.Thm_QEC_Coding_BitTuring_UnaryArithmetic_Remainder_input_injective
import Theorems.hex_95.hex_00.Thm_QEC_Coding_BitTuring_UnaryOutputEquality_input_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly
open Turing StateTransition FieldProjection
open Turing StateTransition FieldProjection
open Turing FieldProjection

theorem QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly.input_injective : Function.Injective input := by sorry
