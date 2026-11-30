-- Prove2me | Theorems.hex_d3.hex_76.Thm_QEC_Coding_TannerLiftedProduct_LPSPSLSearchMachine_input_injective
-- name    : QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine.input_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:09:57.384177+00:00
-- url     : https://prove2.me/theorems/d3768b8d-55e9-4ee9-b597-1cefe72b0505
-- title:
--   LPSPSLSearch Machine: input injective
-- statement:
--   Actual original-quotient search, source record identity, remaining-row induction or polynomial certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPSLSearchMachine.lean#L412-L421
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPSLSearchMachine.lean#L412-L421

import Definitions.hex_a9.hex_93.Def_QEC_Coding_BitTuring_BooleanSwitch
import Definitions.hex_ee.hex_42.Def_QEC_Coding_BitTuring_UnarySuffixEmpty
import Definitions.hex_ef.hex_00.Def_QEC_Coding_BitTuring_UnaryTailProjection
import Definitions.hex_ac.hex_7f.Def_QEC_Coding_BitTuring_FlagLoop
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_ea.hex_95.Def_QEC_Coding_ExpanderCodes_LPSPSLEqualityMachine
import Definitions.hex_0c.hex_0d.Def_QEC_Coding_ExpanderCodes_LPSRetainedPrefixQueries
import Definitions.hex_ae.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSPSLSearchMachine
import Theorems.hex_56.hex_e7.Thm_QEC_Coding_BitTuring_UnaryArithmetic_DeterminantPredicate_input_injective
import Theorems.hex_67.hex_a5.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_input_injective
import Theorems.hex_8a.hex_2b.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularAdjugate_input_injective
import Theorems.hex_ff.hex_9e.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularDot_input_injective
import Theorems.hex_38.hex_7e.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularInverse_input_injective
import Theorems.hex_60.hex_20.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularMatrixProduct_input_injective
import Theorems.hex_05.hex_e7.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularNegation_input_injective
import Theorems.hex_91.hex_3d.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularProduct_input_injective
import Theorems.hex_81.hex_c9.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ModularSum_input_injective
import Theorems.hex_f6.hex_94.Thm_QEC_Coding_BitTuring_UnaryArithmetic_PSLComparison_input_injective
import Theorems.hex_e3.hex_a9.Thm_QEC_Coding_BitTuring_UnaryArithmetic_PrefixProjection_input_injective
import Theorems.hex_c7.hex_38.Thm_QEC_Coding_BitTuring_UnaryArithmetic_ProductSearch_input_injective
import Theorems.hex_6d.hex_0c.Thm_QEC_Coding_BitTuring_UnaryArithmetic_QuaternionAssembly_input_injective
import Theorems.hex_0a.hex_c0.Thm_QEC_Coding_BitTuring_UnaryArithmetic_Remainder_input_injective
import Theorems.hex_de.hex_f1.Thm_QEC_Coding_BitTuring_UnaryArithmetic_SquareRoot_input_injective
import Theorems.hex_95.hex_00.Thm_QEC_Coding_BitTuring_UnaryOutputEquality_input_injective
import Theorems.hex_07.hex_c3.Thm_QEC_Coding_TannerLiftedProduct_LPSPSLEqualityMachine_input_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine._p2m_local_instance_25ca2d8bb9_350

theorem QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine.input_injective (q:ℕ) (hq:0<q):
 Function.Injective (fun x:SL(2,ZMod q)×List SL(2,ZMod q)=>input q x.1 x.2):= by sorry
