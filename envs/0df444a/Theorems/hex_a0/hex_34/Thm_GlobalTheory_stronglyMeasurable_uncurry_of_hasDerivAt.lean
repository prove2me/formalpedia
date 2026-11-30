-- Prove2me | Theorems.hex_a0.hex_34.Thm_GlobalTheory_stronglyMeasurable_uncurry_of_hasDerivAt
-- name    : GlobalTheory.stronglyMeasurable_uncurry_of_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:10.555975+00:00
-- url     : https://prove2.me/theorems/a0349196-c451-4022-94e4-6190e12c2696
-- title:
--   Global Theory: strongly Measurable uncurry of has Deriv At
-- statement:
--   The Global Theory construction uses the strongly Measurable uncurry of has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L64-L79

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology

theorem GlobalTheory.stronglyMeasurable_uncurry_of_hasDerivAt {α : Type} [MeasurableSpace α]
    (H H' : ℝ → α → ℂ) (h : ∀ x s, HasDerivAt (fun r => H r x) (H' s x) s)
    (hm : StronglyMeasurable (Function.uncurry H)) :
    StronglyMeasurable (Function.uncurry H') := by sorry
