-- Prove2me | Theorems.hex_8c.hex_6f.Thm_GlobalTheory_KCoh_pull_apply
-- name    : GlobalTheory.KCoh.pull_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:29.512895+00:00
-- url     : https://prove2.me/theorems/8c6fa425-a619-4d9f-8083-093961d8724c
-- title:
--   KCoh: pull apply
-- statement:
--   The KCoh construction uses the pull apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L91-L91

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KCoh
variable {R : Type*} [CommRing R] {G : Type*} [Group G]
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

theorem GlobalTheory.KCoh.pull_apply {S S' : Type*} (π : S' → S) (f : S → M) (s : S') : pull (R := R) π f s = f (π s) := by sorry

attribute [defeq] GlobalTheory.KCoh.pull_apply
