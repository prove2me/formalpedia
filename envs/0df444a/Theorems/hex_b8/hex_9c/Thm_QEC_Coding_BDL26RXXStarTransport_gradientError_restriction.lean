-- Prove2me | Theorems.hex_b8.hex_9c.Thm_QEC_Coding_BDL26RXXStarTransport_gradientError_restriction
-- name    : QEC.Coding.BDL26RXXStarTransport.gradientError_restriction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:35:45.481217+00:00
-- url     : https://prove2.me/theorems/b89c2732-fc0d-4a07-a8b7-3b3b225fb9c1
-- title:
--   BDL26 RXXStar Transport: gradient Error restriction
-- statement:
--   The BDL26 RXXStar Transport construction uses the gradient Error restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L272-L274
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L272-L274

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

theorem QEC.Coding.BDL26RXXStarTransport.gradientError_restriction (x : XCoord S i) :
    restrictWordLinear ((rxLx S depth i h).correctionRegion x) (gradientError S depth i h x) =
      boundaryGradient S depth i h x := by sorry
