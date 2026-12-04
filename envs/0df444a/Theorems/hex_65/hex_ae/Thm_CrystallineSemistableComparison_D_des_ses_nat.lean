-- Prove2me | Theorems.hex_65.hex_ae.Thm_CrystallineSemistableComparison_D_des_ses_nat
-- name    : CrystallineSemistableComparison.D.des_ses_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:34.529035+00:00
-- url     : https://prove2.me/theorems/65ae974c-614c-5117-8156-d6bc801277c8
-- title:
--   D: des ses nat
-- statement:
--   The D construction uses the des ses nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L92-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean#L92-L114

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

theorem CrystallineSemistableComparison.D.des_ses_nat {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    {G₁ G₂ G₃ : C ⥤ ModuleCat.{w} R} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃)
    (hi : ∀ A, Function.Injective (α.app A).hom) (he : ∀ A, Function.Exact (α.app A).hom (β.app A).hom)
    (hs : ∀ A, Function.Surjective (β.app A).hom) (s : R) :
    (DesJ j G₁ s → DesJ j G₃ s → DesJ j G₂ (s ^ 3)) ∧ (DesJ j G₂ s → DesJ j G₃ s → DesJ j G₁ (s ^ 3)) := by sorry
