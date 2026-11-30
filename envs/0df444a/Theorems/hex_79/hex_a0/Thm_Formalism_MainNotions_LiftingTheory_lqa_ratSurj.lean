-- Prove2me | Theorems.hex_79.hex_a0.Thm_Formalism_MainNotions_LiftingTheory_lqa_ratSurj
-- name    : Formalism.MainNotions.LiftingTheory.lqa_ratSurj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:23.004123+00:00
-- url     : https://prove2.me/theorems/79a027fe-5530-501b-97ae-434776c32236
-- title:
--   Lifting Theory: lqa rat Surj
-- statement:
--   The Lifting Theory construction uses the lqa rat Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4184-L4188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4184-L4188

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

theorem Formalism.MainNotions.LiftingTheory.lqa_ratSurj (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : ∀ x₀ : D₀, ∃ x, B.X • x = x₀)
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N)
    (H : ∀ y₁ z₁, W₁.C1 y₁ z₁ → (∃ w, ι.f w = W₁.d1 y₁ z₁) →
      ∃ k : ℕ, ∃ y₀ z₀, W₀.C1 y₀ z₀ ∧ ι.f (W₀.d1 y₀ z₀) = ((B.p : O) ^ k) • W₁.d1 y₁ z₁) :
    Formalism.CoboundaryTransfers.RatSurj (lqaS ι hX hinj hsat) := by sorry
