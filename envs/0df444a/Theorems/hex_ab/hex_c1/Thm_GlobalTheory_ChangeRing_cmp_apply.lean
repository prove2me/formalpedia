-- Prove2me | Theorems.hex_ab.hex_c1.Thm_GlobalTheory_ChangeRing_cmp_apply
-- name    : GlobalTheory.ChangeRing.cmp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:00.398629+00:00
-- url     : https://prove2.me/theorems/abc1e51c-56a7-4d46-b8f1-4ec0f36fbf8f
-- title:
--   Change Ring: cmp apply
-- statement:
--   The Change Ring construction uses the cmp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L343-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L343-L344

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite Abelian
open GlobalTheory GlobalTheory.ChangeRing
universe w w' w'' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
attribute [local instance] Ext.subsingleton_of_injective
attribute [local instance] isGrothendieckAbelian_sheaf
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

theorem GlobalTheory.ChangeRing.cmp_apply (T : Cᵒᵖ ⥤ Type 1) (G : Sheaf J (ModuleCat.{1} S)) (n : ℕ) (y : Ext.{1} ((freeSheaf J S).obj T) G n) :
    cmp J f T G n y = (Ext.mk₀ (freeUnit J f T)).comp (y.mapExactFunctor (res J f)) (zero_add n) := by sorry
