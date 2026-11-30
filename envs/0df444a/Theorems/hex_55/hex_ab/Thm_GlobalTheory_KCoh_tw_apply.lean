-- Prove2me | Theorems.hex_55.hex_ab.Thm_GlobalTheory_KCoh_tw_apply
-- name    : GlobalTheory.KCoh.tw_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:54.765858+00:00
-- url     : https://prove2.me/theorems/55ab89c3-60ad-44cb-8078-f848e8492fd7
-- title:
--   KCoh: tw apply
-- statement:
--   The KCoh construction uses the tw apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L88-L89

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

theorem GlobalTheory.KCoh.tw_apply (χ : G →* Rˣ) (ρ : Representation R G M) (g : G) (m : M) :
    tw χ ρ g m = (χ g : R) • ρ g m := by sorry

attribute [defeq] GlobalTheory.KCoh.tw_apply
