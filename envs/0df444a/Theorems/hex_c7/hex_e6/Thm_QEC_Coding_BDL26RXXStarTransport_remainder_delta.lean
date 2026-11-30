-- Prove2me | Theorems.hex_c7.hex_e6.Thm_QEC_Coding_BDL26RXXStarTransport_remainder_delta
-- name    : QEC.Coding.BDL26RXXStarTransport.remainder_delta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:05:19.876261+00:00
-- url     : https://prove2.me/theorems/c7e65f82-e438-44b6-b94a-72cb7da55695
-- title:
--   BDL26 RXXStar Transport: remainder delta
-- statement:
--   The BDL26 RXXStar Transport construction uses the remainder delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L249-L252
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L249-L252

import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.remainder_delta (x : XCoord S i) (a b : Upper S depth i) :
    (indexedFamily S depth).coboundary1 i.succ (remainder S depth i h x a b) =
      ((indexedDecoderData S depth).selectedMap i).map2 (coarseSum S depth i h a b).val := by sorry
