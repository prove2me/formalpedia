-- Prove2me | Theorems.hex_77.hex_40.Thm_CrystallineSemistableComparison_Onto_RCupLaws_cup_comm
-- name    : CrystallineSemistableComparison.Onto.RCupLaws.cup_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:26:17.860515+00:00
-- url     : https://prove2.me/theorems/77403c54-1206-52c4-a79f-345a8aa87942
-- title:
--   RCup Laws: cup comm
-- statement:
--   The RCup Laws construction uses the cup comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L207-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L207-L218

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

theorem CrystallineSemistableComparison.Onto.RCupLaws.cup_comm {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
    (P : CH.Pairing F₁ F₂ F₃) (P' : CH.Pairing F₂ F₁ F₃) (hP : ∀ T x y, P'.μ T y x = P.μ T x y) {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n) (x : CH.H F₁ p) (y : CH.H F₂ q) :
    P.cup h x y = (-1 : ℤ) ^ (p * q) • P'.cup h' y x := by sorry
