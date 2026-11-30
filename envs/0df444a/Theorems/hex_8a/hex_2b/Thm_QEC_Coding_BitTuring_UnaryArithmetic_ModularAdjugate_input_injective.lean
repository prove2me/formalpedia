-- Prove2me | Theorems.hex_8a.hex_2b.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularAdjugate_input_injective
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.ModularAdjugate.input_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T08:16:26.555096+00:00
-- url     : https://prove2.me/theorems/8a2be399-b42e-4f5d-ae17-44f3d4b4a4c9
-- title:
--   Modular Adjugate: input injective
-- statement:
--   The encoded input distinguishes every non-proof domain parameter.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryModularAdjugate.lean#L230-L241
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryModularAdjugate.lean#L230-L241

import Definitions.hex_24.hex_1c.Def_QEC_Coding_BitTuring_UnaryModularNegation
import Definitions.hex_4f.hex_24.Def_QEC_Coding_BitTuring_BitDelimiters
import Definitions.hex_fa.hex_eb.Def_QEC_Coding_BitTuring_UnaryInverseInput
import Definitions.hex_17.hex_2d.Def_QEC_Coding_BitTuring_UnaryModularAdjugate
import Theorems.hex_67.hex_a5.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_input_injective
import Theorems.hex_05.hex_e7.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularNegation_input_injective
import Theorems.hex_91.hex_3d.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularProduct_input_injective
import Theorems.hex_0a.hex_c0.Thm_QEC_Coding_BitTuring_UnaryArithmetic_Remainder_input_injective
import Theorems.hex_95.hex_00.Thm_QEC_Coding_BitTuring_UnaryOutputEquality_input_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.ModularAdjugate
open Turing
open FieldProjection

theorem QEC.Coding.BitTuring.UnaryArithmetic.ModularAdjugate.input_injective : Function.Injective input := by sorry
