-- Prove2me | Theorems.hex_d0.hex_a5.Thm_GlobalTheory_ChangeRing_change_smul
-- name    : GlobalTheory.ChangeRing.change_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:00.435105+00:00
-- url     : https://prove2.me/theorems/d0a5f93d-bbe2-4a80-9487-8b6ff8e697d5
-- title:
--   Change Ring: change smul
-- statement:
--   The Change Ring construction uses the change smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L376-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L376-L380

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

theorem GlobalTheory.ChangeRing.change_smul (u : F ⟶ (res J f).obj G) (T : Cᵒᵖ ⥤ Type 1) (n : ℕ) (r : R)
    (x : Ext.{1} ((freeSheaf J R).obj T) F n) : change J f u T n (r • x) = f r • change J f u T n x := by sorry
