-- Prove2me | Theorems.hex_58.hex_97.Thm_GlobalTheory_SecondOrderNbhd_isNilpotent_span_of_sq
-- name    : GlobalTheory.SecondOrderNbhd.isNilpotent_span_of_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:02:15.517826+00:00
-- url     : https://prove2.me/theorems/589734f8-ef74-51e7-8f62-8fc70238fb68
-- title:
--   Second Order Nbhd: is Nilpotent span of sq
-- statement:
--   The Second Order Nbhd construction uses the is Nilpotent span of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhdCommutingDerivations.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhdCommutingDerivations.lean#L28-L32

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.SecondOrderNbhd
open TrivSqZeroExt

theorem GlobalTheory.SecondOrderNbhd.isNilpotent_span_of_sq {C : Type} [CommRing C] {e : C} (h : e * e = 0) :
    IsNilpotent (Ideal.span {e}) := by sorry
