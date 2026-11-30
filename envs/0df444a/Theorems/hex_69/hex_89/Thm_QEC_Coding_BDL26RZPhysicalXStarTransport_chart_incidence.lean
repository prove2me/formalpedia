-- Prove2me | Theorems.hex_69.hex_89.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_chart_incidence
-- name    : QEC.Coding.BDL26RZPhysicalXStarTransport.chart_incidence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:34:46.452631+00:00
-- url     : https://prove2.me/theorems/69892979-80da-4343-8c8a-1a41b260db74
-- title:
--   BDL26 RZPhysical XStar Transport: chart incidence
-- statement:
--   The BDL26 RZPhysical XStar Transport construction uses the chart incidence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L191-L195
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L191-L195

import Definitions.hex_02.hex_fb.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalStarTransport
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Mathlib.Tactic
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Theorems.hex_e4.hex_b8.Thm_QEC_Coding_BDL26RXPhysicalStarTransport_chart_incidence
import Theorems.hex_d5.hex_0f.Thm_QEC_Coding_BDL26RZPhysicalStarTransport_chart_incidence

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RZPhysicalXStarTransport
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26DecodingGraph BDL26IndexedDecoder BDL26RZLocalReplacement
open BDL26RZMap1CoordinateBridge BDL26ReplacementSupport BDL26LevelTwoDistance
open BDL26ReplacementCochainMaps BDL26RZDecoderAdapter BDL26RZErrorPullback
open BDL26RZFiniteBlockTransport MultiscaleDecoder
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (odd : ¬i.val%2=0)

theorem QEC.Coding.BDL26RZPhysicalXStarTransport.chart_incidence (x : RZX (Old S depth i) S) (r : RZQ (Old S depth i) S) :
    (state S (i.val+1)).presentation.xq
      (upperXChart S depth i odd x) (upperQChart S depth i odd r)=
      rzXQIncidence (Old S depth i) (state S i.val).admissible.toTannerSquareAdmissible S x r := by sorry
