-- Prove2me | Theorems.hex_82.hex_cf.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_gradient_updated
-- name    : QEC.Coding.BDL26RZPhysicalXStarTransport.gradient_updated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:43:38.786538+00:00
-- url     : https://prove2.me/theorems/82cfeb0e-3c5c-440a-b633-0e91bb104173
-- title:
--   BDL26 RZPhysical XStar Transport: gradient updated
-- statement:
--   The BDL26 RZPhysical XStar Transport construction uses the gradient updated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L468-L471
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L468-L471

import Definitions.hex_02.hex_fb.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalStarTransport
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Mathlib.Tactic
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Theorems.hex_7f.hex_f7.Thm_QEC_Coding_BDL26RXPhysicalStarTransport_gradient_updated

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

theorem QEC.Coding.BDL26RZPhysicalXStarTransport.gradient_updated (u : FamilyX S depth i.succ) (a : Upper S depth i) :
    updated S depth i odd a (a+gradient S depth i u)=gradient S depth i u := by sorry
