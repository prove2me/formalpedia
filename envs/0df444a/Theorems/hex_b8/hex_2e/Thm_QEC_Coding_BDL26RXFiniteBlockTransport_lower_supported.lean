-- Prove2me | Theorems.hex_b8.hex_2e.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_supported
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.lower_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:55:28.496333+00:00
-- url     : https://prove2.me/theorems/b82e5e0f-c927-42e9-aa7a-d18540693d82
-- title:
--   BDL26 RXFinite Block Transport: lower supported
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the lower supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L411-L424
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L411-L424

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Theorems.hex_95.hex_a7.Thm_QEC_Coding_BDL26RXQBlockTransport_lower_supported
import Theorems.hex_55.hex_a0.Thm_QEC_Coding_BDL26RXXStarTransport_lower_supported

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.lower_supported (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i))
    (a b : Upper S depth i) (he : Localized S depth i h X0 Q0 a b) :
    hammingSupport (L S depth i h X0 a b) ⊆ neighbors S depth i X0 Q0 := by sorry
