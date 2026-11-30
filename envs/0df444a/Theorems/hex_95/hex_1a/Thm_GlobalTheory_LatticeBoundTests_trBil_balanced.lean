-- Prove2me | Theorems.hex_95.hex_1a.Thm_GlobalTheory_LatticeBoundTests_trBil_balanced
-- name    : GlobalTheory.LatticeBoundTests.trBil_balanced
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T17:58:28.249285+00:00
-- url     : https://prove2.me/theorems/951a086a-5f9d-4675-92e7-44c2f41dc519
-- title:
--   Lattice Bound Tests: tr Bil balanced
-- statement:
--   The Lattice Bound Tests construction uses the tr Bil balanced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PremisesInhabited.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PremisesInhabited.lean#L36-L45

import Mathlib
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBoundTests
open NumberField
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LatticeBoundTests.trBil_balanced (c c' : 𝓞 E) (hc : (c' : E) = IsCMField.complexConj E c) (x y : 𝓞 E) :
    trBil E (c • x) y = trBil E x (c' • y) := by sorry
