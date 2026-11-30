-- Prove2me | Theorems.hex_ba.hex_bf.Thm_QEC_Coding_TannerLiftedProduct_LPSPSLSearchMachine_found_iff
-- name    : QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine.found_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:07:19.513873+00:00
-- url     : https://prove2.me/theorems/babff79e-b414-43ec-a987-1389f8a98f44
-- title:
--   LPSPSLSearch Machine: found iff
-- statement:
--   Actual original-quotient search, source record identity, remaining-row induction or polynomial certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPSLSearchMachine.lean#L354-L357
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSPSLSearchMachine.lean#L354-L357

import Definitions.hex_a9.hex_93.Def_QEC_Coding_BitTuring_BooleanSwitch
import Definitions.hex_ee.hex_42.Def_QEC_Coding_BitTuring_UnarySuffixEmpty
import Definitions.hex_ef.hex_00.Def_QEC_Coding_BitTuring_UnaryTailProjection
import Definitions.hex_ac.hex_7f.Def_QEC_Coding_BitTuring_FlagLoop
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_ea.hex_95.Def_QEC_Coding_ExpanderCodes_LPSPSLEqualityMachine
import Definitions.hex_0c.hex_0d.Def_QEC_Coding_ExpanderCodes_LPSRetainedPrefixQueries
import Definitions.hex_ae.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSPSLSearchMachine
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine._p2m_local_instance_25ca2d8bb9_350

theorem QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine.found_iff (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)) (R:List SL(2,ZMod q)):
 found q A R=true ↔ quotient q A∈R.map (quotient q):= by sorry
