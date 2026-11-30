-- Prove2me | Theorems.hex_97.hex_45.Thm_QEC_Coding_BDL26RXXStarTransport_localPotential_self
-- name    : QEC.Coding.BDL26RXXStarTransport.localPotential_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:54:25.221799+00:00
-- url     : https://prove2.me/theorems/97458406-9d90-4f1e-9dc3-a9280f302796
-- title:
--   BDL26 RXXStar Transport: local Potential self
-- statement:
--   The BDL26 RXXStar Transport construction uses the local Potential self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L421-L423
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L421-L423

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

theorem QEC.Coding.BDL26RXXStarTransport.localPotential_self (x : XCoord S i) (a : Upper S depth i) :
    localPotential S depth i h x a a=0 := by sorry
