-- Prove2me | Theorems.hex_54.hex_ad.Thm_QEC_Coding_BDL26RXPhysicalStarTransport_gradient_localized
-- name    : QEC.Coding.BDL26RXPhysicalStarTransport.gradient_localized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:12:55.898326+00:00
-- url     : https://prove2.me/theorems/54ad385a-e1fd-463c-b662-9040b5917d60
-- title:
--   BDL26 RXPhysical Star Transport: gradient localized
-- statement:
--   The BDL26 RXPhysical Star Transport construction uses the gradient localized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXPhysicalStarTransport.lean#L398-L401
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXPhysicalStarTransport.lean#L398-L401

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Mathlib.Tactic
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXPhysicalStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport
open BDL26RXLocalReplacement BDL26ReplacementSupport MultiscaleDecoder
open RXCoarseGraining RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXPhysicalStarTransport.gradient_localized (u : FamilyX S depth i.succ) (a : Upper S depth i) :
    Localized S depth i u a (a+gradient S depth i u) := by sorry
