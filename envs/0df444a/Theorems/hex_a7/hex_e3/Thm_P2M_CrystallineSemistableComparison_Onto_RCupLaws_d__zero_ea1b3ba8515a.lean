-- Prove2me | Theorems.hex_a7.hex_e3.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_ea1b3ba8515a
-- name    : P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_ea1b3ba8515a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:15.036925+00:00
-- url     : https://prove2.me/theorems/a7e39495-af3c-584f-928c-8feb787457b2
-- title:
--   P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero ea1b3ba8515a: P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero ea1b3ba8515a
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero ea1b3ba8515a construction uses the P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero ea1b3ba8515a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L62-L63

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_a9.hex_e7.Thm_P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e
import Theorems.hex_4f.hex_6b.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
import Theorems.hex_0b.hex_b5.Thm_P2M_GlobalTheory_PrAcyc_d__zero_070bca9c8cbb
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

theorem P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_ea1b3ba8515a {N r : ℕ} (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (β : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨0, r, α, β⟩ : Pr N) = 0 := by sorry

alias «CrystallineSemistableComparison».«Onto».«RCupLaws».«d₁_zero» := P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_ea1b3ba8515a
