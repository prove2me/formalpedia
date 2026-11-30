-- Prove2me | Theorems.hex_76.hex_83.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_remainder_supported
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.remainder_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:48:01.649612+00:00
-- url     : https://prove2.me/theorems/7683e8a7-a84d-4503-beba-4352222e8501
-- title:
--   BDL26 RXFinite Block Transport: remainder supported
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the remainder supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L373-L385
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L373-L385

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Theorems.hex_aa.hex_10.Thm_QEC_Coding_BDL26RXXStarTransport_remainder_supported

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.remainder_supported (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i))
    (a b : Upper S depth i) (he : Localized S depth i h X0 Q0 a b) :
    hammingSupport (R S depth i h X0 a b) ⊆ qBlocks S depth i h (neighbors S depth i X0 Q0) := by sorry
