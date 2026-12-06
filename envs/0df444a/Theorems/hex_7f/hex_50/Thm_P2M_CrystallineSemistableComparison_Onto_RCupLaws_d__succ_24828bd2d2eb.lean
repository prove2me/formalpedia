-- Prove2me | Theorems.hex_7f.hex_50.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_24828bd2d2eb
-- name    : P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_24828bd2d2eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:26:33.973481+00:00
-- url     : https://prove2.me/theorems/7f502a67-b13c-5178-a0ca-58a8137aa294
-- title:
--   P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 24828bd2d2eb: P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 24828bd2d2eb
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 24828bd2d2eb construction uses the P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 24828bd2d2eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L73-L76

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_e3.hex_0f.Thm_P2M_GlobalTheory_EtC_AWChain_d__succ_7c66e22ac7bc
import Theorems.hex_1f.hex_1c.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
import Theorems.hex_e9.hex_58.Thm_P2M_GlobalTheory_PrAcyc_d__succ_4856d47cdbe5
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

theorem P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_24828bd2d2eb {N a r : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk N)
    (β : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨a, r + 1, α, β⟩ : Pr N) =
      ∑ j : Fin (r + 2), Finsupp.single (⟨a, r, α, SimplexCategory.δ j ≫ β⟩ : Pr N) ((-1) ^ (j : ℕ)) := by sorry

alias «CrystallineSemistableComparison».«Onto».«RCupLaws».«d₂_succ» := P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_24828bd2d2eb
