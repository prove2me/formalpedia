-- Prove2me | Theorems.hex_b6.hex_68.Thm_GlobalTheory_ChangeRing_mapExactFunctor_natTrans
-- name    : GlobalTheory.ChangeRing.mapExactFunctor_natTrans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:50:04.112277+00:00
-- url     : https://prove2.me/theorems/b668ad65-8ab6-4a81-8f78-6438e25069cf
-- title:
--   Change Ring: map Exact Functor nat Trans
-- statement:
--   The Change Ring construction uses the map Exact Functor nat Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L118-L138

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
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w'} B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w''} D]
attribute [local instance] Ext.subsingleton_of_injective
variable (Φ : A ⥤ B) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

theorem GlobalTheory.ChangeRing.mapExactFunctor_natTrans (Ψ : A ⥤ B) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (τ : Φ ⟶ Ψ) (n : ℕ) {Z F : A} (x : Ext.{w} Z F n) :
    (x.mapExactFunctor.{w, w'} Φ).comp (Ext.mk₀ (τ.app F)) (add_zero n) =
      (Ext.mk₀ (τ.app Z)).comp (x.mapExactFunctor.{w, w'} Ψ) (zero_add n) := by sorry
