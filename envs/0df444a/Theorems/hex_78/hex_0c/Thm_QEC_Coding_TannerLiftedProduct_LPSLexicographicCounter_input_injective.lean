-- Prove2me | Theorems.hex_78.hex_0c.Thm_QEC_Coding_TannerLiftedProduct_LPSLexicographicCounter_input_injective
-- name    : QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter.input_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:56:15.670207+00:00
-- url     : https://prove2.me/theorems/780c53fd-a77c-49e5-9c7e-bb8afb09faf4
-- title:
--   LPSLexicographic Counter: input injective
-- statement:
--   Exact original ordered-list correspondence and actual faithful sl/psl source counter/traversal certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSLexicographicCounter.lean#L162-L165
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSLexicographicCounter.lean#L162-L165

import Definitions.hex_48.hex_f1.Def_QEC_Coding_BitTuring_UnaryRippleCounterTraversal
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Definitions.hex_91.hex_de.Def_QEC_Coding_ExpanderCodes_LPSLexicographicCounter
import Theorems.hex_67.hex_a5.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_input_injective
import Theorems.hex_91.hex_3d.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularProduct_input_injective
import Theorems.hex_e3.hex_a9.Thm_QEC_Coding_BitTuring_UnaryArithmetic_PrefixProjection_input_injective
import Theorems.hex_0a.hex_c0.Thm_QEC_Coding_BitTuring_UnaryArithmetic_Remainder_input_injective
import Theorems.hex_03.hex_ee.Thm_QEC_Coding_BitTuring_UnaryArithmetic_RippleCounter_input_injective
import Theorems.hex_95.hex_00.Thm_QEC_Coding_BitTuring_UnaryOutputEquality_input_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct

theorem QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter.input_injective (q:ℕ):Function.Injective (input q):= by sorry
