-- Prove2me | Theorems.hex_ad.hex_f4.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_coarse_supported
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.coarse_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T15:34:04.980813+00:00
-- url     : https://prove2.me/theorems/adf429c4-d9e6-42c3-b87c-fe914c68291e
-- title:
--   BDL26 RXFinite Block Transport: coarse supported
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the coarse supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L495-L506
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L495-L506

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Theorems.hex_05.hex_0d.Thm_QEC_Coding_BDL26RXXStarTransport_coarse_supported

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.coarse_supported (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i))
    (a b : Upper S depth i) (he : Localized S depth i h X0 Q0 a b) :
    hammingSupport (coarseSum S depth i h a b).val ⊆ neighborZ S depth i X0 Q0 := by sorry
