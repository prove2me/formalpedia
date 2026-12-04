-- Prove2me | Theorems.hex_88.hex_f8.Thm_CrystallineSemistableComparison_D_des_ses
-- name    : CrystallineSemistableComparison.D.des_ses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:24.98285+00:00
-- url     : https://prove2.me/theorems/88f8967c-dc32-53d7-8dfa-87a69b42bc6e
-- title:
--   D: des ses
-- statement:
--   The D construction uses the des ses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L116-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L116-L130

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁

theorem CrystallineSemistableComparison.D.des_ses {R R₁ R₂ R₃ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₃] (σ₁ : R →+* R₁) (σ₂ : R →+* R₂) (σ₃ : R →+* R₃)
    {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F₁ : C ⥤ ModuleCat.{w} R₁) (F₂ : C ⥤ ModuleCat.{w} R₂) (F₃ : C ⥤ ModuleCat.{w} R₃)
    (α : ∀ A : C, F₁.obj A →+ F₂.obj A) (β : ∀ A : C, F₂.obj A →+ F₃.obj A)
    (hα : ∀ A (a : R) x, α A (σ₁ a • x) = σ₂ a • α A x) (hβ : ∀ A (a : R) x, β A (σ₂ a • x) = σ₃ a • β A x)
    (nα : ∀ {A B : C} (f : A ⟶ B) x, α B ((F₁.map f).hom x) = (F₂.map f).hom (α A x))
    (nβ : ∀ {A B : C} (f : A ⟶ B) x, β B ((F₂.map f).hom x) = (F₃.map f).hom (β A x))
    (hi : ∀ A, Function.Injective (α A)) (he : ∀ A, Function.Exact (α A) (β A)) (hs : ∀ A, Function.Surjective (β A)) (s : R) :
    (DesJ j F₁ (σ₁ s) → DesJ j F₃ (σ₃ s) → DesJ j F₂ (σ₂ (s ^ 3))) ∧
    (DesJ j F₂ (σ₂ s) → DesJ j F₃ (σ₃ s) → DesJ j F₁ (σ₁ (s ^ 3))) := by sorry
