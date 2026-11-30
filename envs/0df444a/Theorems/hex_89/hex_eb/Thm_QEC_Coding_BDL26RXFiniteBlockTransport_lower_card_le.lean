-- Prove2me | Theorems.hex_89.hex_eb.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_card_le
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.lower_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:31:52.501499+00:00
-- url     : https://prove2.me/theorems/89ebb991-8665-4748-9d81-055c9c0bc092
-- title:
--   BDL26 RXFinite Block Transport: lower card le
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the lower card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L534-L537
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L534-L537

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.lower_card_le (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i))
    (a b : Upper S depth i) (he : Localized S depth i h X0 Q0 a b) :
    (hammingSupport (L S depth i h X0 a b)).card ≤ (neighbors S depth i X0 Q0).card := by sorry
