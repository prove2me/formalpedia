-- Prove2me | Theorems.hex_9a.hex_45.Thm_QEC_Coding_BDL26RXXStarTransport_error_q_zero
-- name    : QEC.Coding.BDL26RXXStarTransport.error_q_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:43:50.412361+00:00
-- url     : https://prove2.me/theorems/9a458afe-5657-4296-abff-28593083c8ad
-- title:
--   BDL26 RXXStar Transport: error q zero
-- statement:
--   The BDL26 RXXStar Transport construction uses the error q zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L122-L127
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L122-L127

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.error_q_zero (x : XCoord S i) (e : Upper S depth i)
    (he : hammingSupport e ⊆ (rxLx S depth i h).correctionRegion x)
    (q : QCoord S i) : restrictWordLinear ((rxLq S depth i h).correctionRegion q) e=0 := by sorry
