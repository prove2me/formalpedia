-- Prove2me | Theorems.hex_49.hex_26.Thm_CrystallineSemistableComparison_Onto_RCupLaws_val_mk
-- name    : CrystallineSemistableComparison.Onto.RCupLaws.val_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:22.07165+00:00
-- url     : https://prove2.me/theorems/492675d2-707f-5df4-9320-5aa945a9cc76
-- title:
--   RCup Laws: val mk
-- statement:
--   The RCup Laws construction uses the val mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L56-L60

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)

theorem CrystallineSemistableComparison.Onto.RCupLaws.val_mk {N : ℕ} (s : ComposableArrows C N) (α : SimplexCategory.mk p ⟶ SimplexCategory.mk N)
    (β : SimplexCategory.mk q ⟶ SimplexCategory.mk N) :
    val P f g s ⟨p, q, α, β⟩ = P.μ _ (CH.term F₁ s f (fun i : Fin (p + 1) => α.toOrderHom i) α.toOrderHom.monotone)
      (CH.term F₂ s g (fun i : Fin (q + 1) => β.toOrderHom i) β.toOrderHom.monotone) := by sorry
