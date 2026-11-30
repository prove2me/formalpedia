-- Prove2me | Theorems.hex_84.hex_e7.Thm_P2M_GlobalTheory_ChangeRing_change_mk__5b63cd28e11e
-- name    : P2M_GlobalTheory_ChangeRing_change_mk__5b63cd28e11e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:56:34.335341+00:00
-- url     : https://prove2.me/theorems/84e7a4c4-1c4a-4282-b563-3b37311fa100
-- title:
--   P2 M Global Theory Change Ring change mk  5b63cd28e11e: P2 M Global Theory Change Ring change mk  5b63cd28e11e
-- statement:
--   The P2 M Global Theory Change Ring change mk  5b63cd28e11e construction uses the P2 M Global Theory Change Ring change mk  5b63cd28e11e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L356-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L356-L360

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
variable {F F' : Sheaf J (ModuleCat.{1} R)} {G G' : Sheaf J (ModuleCat.{1} S)}

theorem P2M_GlobalTheory_ChangeRing_change_mk__5b63cd28e11e (u : F ⟶ (res J f).obj G) (T : Cᵒᵖ ⥤ Type 1) (g : (freeSheaf J R).obj T ⟶ F) :
    change J f u T 0 (Ext.mk₀ g) = Ext.mk₀ ((resEquiv J f T G).symm (g ≫ u)) := by sorry

alias «GlobalTheory».«ChangeRing».«change_mk₀» := P2M_GlobalTheory_ChangeRing_change_mk__5b63cd28e11e
