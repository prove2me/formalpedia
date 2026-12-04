-- Prove2me | Theorems.hex_b0.hex_cb.Thm_CrystallineSemistableComparison_D_des_semi
-- name    : CrystallineSemistableComparison.D.des_semi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:34:16.103163+00:00
-- url     : https://prove2.me/theorems/b0cb2766-650c-5ab0-b5d5-fd8a28da0f69
-- title:
--   D: des semi
-- statement:
--   The D construction uses the des semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L50-L68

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

theorem CrystallineSemistableComparison.D.des_semi {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F : C ⥤ ModuleCat.{w} R) (F' : C ⥤ ModuleCat.{w} R') (τ : ∀ A : C, F.obj A →+ F'.obj A)
    (hσ : ∀ A (a : R) x, τ A (a • x) = σ a • τ A x) (hb : ∀ A, Function.Bijective (τ A))
    (hn : ∀ {A B : C} (f : A ⟶ B) x, τ B ((F.map f).hom x) = (F'.map f).hom (τ A x)) (s : R) :
    DesJ j F s ↔ DesJ j F' (σ s) := by sorry
