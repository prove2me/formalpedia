-- Prove2me | Theorems.hex_b4.hex_71.Thm_Formalism_MainNotions_LiftingTheory_lqa_use_lifts
-- name    : Formalism.MainNotions.LiftingTheory.lqa_use_lifts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:22.906524+00:00
-- url     : https://prove2.me/theorems/b4716292-4436-5de8-ba17-1b39a45e6eb3
-- title:
--   Lifting Theory: lqa use lifts
-- statement:
--   The Lifting Theory construction uses the lqa use lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4190-L4195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4190-L4195

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}

theorem Formalism.MainNotions.LiftingTheory.lqa_use_lifts (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : ∀ x₀ : D₀, ∃ x, B.X • x = x₀)
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) (c : O)
    (hL : Formalism.CoboundaryTransfers.Lifts (lqaS ι hX hinj hsat) c) (y₁ z₁ : D₁) (hC : W₁.C1 y₁ z₁)
    (hd : ∃ w, ι.f w = W₁.d1 y₁ z₁) :
    ∃ y₁' z₁', W₁.Cocycle y₁' z₁' ∧ (∃ a, ι.f a = y₁' - c • y₁) ∧ ∃ b, ι.f b = z₁' - c • z₁ := by sorry
