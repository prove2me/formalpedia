-- Prove2me | Theorems.hex_96.hex_f3.Thm_QEC_Coding_BDL26RXXStarTransport_lift_boundary_supported
-- name    : QEC.Coding.BDL26RXXStarTransport.lift_boundary_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T07:22:29.734501+00:00
-- url     : https://prove2.me/theorems/96f38dbd-db2f-4751-8866-89dd189f61fb
-- title:
--   BDL26 RXXStar Transport: lift boundary supported
-- statement:
--   The full boundary of an X-local potential may spill into incident Q blocks.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L204-L225
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport/Geometry.lean#L204-L225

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

theorem QEC.Coding.BDL26RXXStarTransport.lift_boundary_supported (x : XCoord S i) (s : LocalPotential S i x) :
    hammingSupport ((indexedFamily S depth).coboundary0 i.succ
      ((rxContract S depth i h).support_decomposition.cxLift0 x s)) ⊆ star1 S depth i h x := by sorry
