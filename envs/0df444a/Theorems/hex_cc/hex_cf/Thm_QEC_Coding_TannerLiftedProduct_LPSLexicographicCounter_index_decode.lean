-- Prove2me | Theorems.hex_cc.hex_cf.Thm_QEC_Coding_TannerLiftedProduct_LPSLexicographicCounter_index_decode
-- name    : QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter.index_decode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:34:26.83487+00:00
-- url     : https://prove2.me/theorems/cccf8acb-f59c-4eb3-b76e-660d8aa35901
-- title:
--   LPSLexicographic Counter: index decode
-- statement:
--   Exact original ordered-list correspondence and actual faithful sl/psl source counter/traversal certificate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSLexicographicCounter.lean#L345-L346
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSLexicographicCounter.lean#L345-L346

import Definitions.hex_48.hex_f1.Def_QEC_Coding_BitTuring_UnaryRippleCounterTraversal
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Definitions.hex_91.hex_de.Def_QEC_Coding_ExpanderCodes_LPSLexicographicCounter
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct

theorem QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter.index_decode (q:ℕ) [Fact q.Prime] (i:Fin (lpsPSLList q).length):
 (lpsPSLEnumerationEquiv q) i=(lpsPSLList q).get i:= by sorry
