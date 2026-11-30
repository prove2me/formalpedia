-- Prove2me | Theorems.hex_c8.hex_37.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_gradient_localized
-- name    : QEC.Coding.BDL26RZPhysicalXStarTransport.gradient_localized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:38:19.226525+00:00
-- url     : https://prove2.me/theorems/c837ee1e-c60c-4913-8e45-9b776a03622d
-- title:
--   BDL26 RZPhysical XStar Transport: gradient localized
-- statement:
--   The BDL26 RZPhysical XStar Transport construction uses the gradient localized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L451-L454
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L451-L454

import Definitions.hex_02.hex_fb.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalStarTransport
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Mathlib.Tactic
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Theorems.hex_54.hex_ad.Thm_QEC_Coding_BDL26RXPhysicalStarTransport_gradient_localized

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

theorem QEC.Coding.BDL26RZPhysicalXStarTransport.gradient_localized (u : FamilyX S depth i.succ) (a : Upper S depth i) :
    Localized S depth i u a (a+gradient S depth i u) := by sorry
