-- Prove2me | Theorems.hex_c8.hex_06.Thm_GlobalTheory_KCoh_sh_apply
-- name    : GlobalTheory.KCoh.sh_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:26.4659+00:00
-- url     : https://prove2.me/theorems/c806d86f-b2ae-5de1-92a3-af66b7f7b19f
-- title:
--   KCoh: sh apply
-- statement:
--   The KCoh construction uses the sh apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L85-L86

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

theorem GlobalTheory.KCoh.sh_apply (S : Type*) [MulAction G S] (ρ : Representation R G M) (g : G) (f : S → M) (s : S) :
    sh S ρ g f s = ρ g (f (g⁻¹ • s)) := by sorry

attribute [defeq] GlobalTheory.KCoh.sh_apply
