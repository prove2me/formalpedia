-- Prove2me | Theorems.hex_92.hex_80.Thm_GlobalTheory_KTypeTest_support_charFn
-- name    : GlobalTheory.KTypeTest.support_charFn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:03.455815+00:00
-- url     : https://prove2.me/theorems/92806dde-7798-4bec-af76-d93ff6eeec9b
-- title:
--   KType Test: support char Fn
-- statement:
--   The KType Test construction uses the support char Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportCharFn.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportCharFn.lean#L19-L22

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportCharFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open scoped Classical
open GlobalTheory GlobalTheory.KTypeTest
variable {G : Type} [Group G] (K : Subgroup G) {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.KTypeTest.support_charFn (σ : Representation ℂ K U) : Function.support (charFn K σ) ⊆ (K : Set G) := by sorry
