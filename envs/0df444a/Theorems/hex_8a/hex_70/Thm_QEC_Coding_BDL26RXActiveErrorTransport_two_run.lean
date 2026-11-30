-- Prove2me | Theorems.hex_8a.hex_70.Thm_QEC_Coding_BDL26RXActiveErrorTransport_two_run
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.two_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T10:53:18.236261+00:00
-- url     : https://prove2.me/theorems/8a707de3-77c4-4588-ab02-71e8ccba0391
-- title:
--   BDL26 RXActive Error Transport: two run
-- statement:
--   Complete unconditional construction; localization and numerical valence are derived internally.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L404-L409
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L404-L409

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_dd.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RXActiveErrorTransport
import Theorems.hex_75.hex_a8.Thm_QEC_Coding_BDL26RXErrorPullback_two_run
import Theorems.hex_8a.hex_c0.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_two_run
import Theorems.hex_8a.hex_e2.Thm_QEC_Coding_BDL26RXQBlockTransport_two_run
import Theorems.hex_64.hex_11.Thm_QEC_Coding_BDL26RXXStarTransport_two_run

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXActiveErrorTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open BDL26BoundedValence BDL26GraphQuantitativeBounds
open scoped BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXActiveErrorTransport.two_run (a b : Upper S depth i) :
    ((indexedDecoderData S depth).selectedMap i).map1 (L S depth i h a b) =
        updated S depth i h a b+(indexedFamily S depth).coboundary0 i.succ (Phi S depth i h a b) ∧
      (indexedFamily S depth).coboundary1 i.castSucc (L S depth i h a b)=(coarseSum S depth i h a b).val ∧
      HammingWeight (L S depth i h a b) ≤ 7*HammingWeight (a+b) := by sorry
