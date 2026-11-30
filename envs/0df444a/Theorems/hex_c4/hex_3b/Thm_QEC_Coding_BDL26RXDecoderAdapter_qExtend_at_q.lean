-- Prove2me | Theorems.hex_c4.hex_3b.Thm_QEC_Coding_BDL26RXDecoderAdapter_qExtend_at_q
-- name    : QEC.Coding.BDL26RXDecoderAdapter.qExtend_at_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:17:39.292308+00:00
-- url     : https://prove2.me/theorems/c43b1a7a-55a7-4f73-9329-dc6a9682e4c7
-- title:
--   BDL26 RXDecoder Adapter: q Extend at q
-- statement:
--   The BDL26 RXDecoder Adapter construction uses the q Extend at q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter/Flow.lean#L41-L44
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter/Flow.lean#L41-L44

import Definitions.hex_81.hex_78.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Coordinates
import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph MultiscaleDecoder
open scoped Classical BigOperators

theorem QEC.Coding.BDL26RXDecoderAdapter.qExtend_at_q (P : TannerSquarePresentation) (S : OddScale) (q : P.Q)
    (w : Word BDL26Field (QDoubleCylinderVertex P q S)) (a : QDoubleCylinderVertex P q S) :
    qExtend P S q w (Sum.inr ⟨q,a⟩) = w a := by sorry
