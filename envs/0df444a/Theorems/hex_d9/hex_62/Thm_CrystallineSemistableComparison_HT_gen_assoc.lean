-- Prove2me | Theorems.hex_d9.hex_62.Thm_CrystallineSemistableComparison_HT_gen_assoc
-- name    : CrystallineSemistableComparison.HT.gen_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:16.386724+00:00
-- url     : https://prove2.me/theorems/d962900e-f529-5bae-845e-16b4059f2618
-- title:
--   HT: gen assoc
-- statement:
--   The HT construction uses the gen assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L24-L45

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]

theorem CrystallineSemistableComparison.HT.gen_assoc {F₁ F₂ F₃ F₁₂ F₂₃ F : C ⥤ ModuleCat.{w} R} (P₁ : Pairing F₁ F₂ F₁₂) (P₂ : Pairing F₁₂ F₃ F)
    (P₃ : Pairing F₂ F₃ F₂₃) (P₄ : Pairing F₁ F₂₃ F)
    (hμ : ∀ T x y z, P₂.μ T (P₁.μ T x y) z = P₄.μ T x (P₃.μ T y z)) {p q r a b n : ℕ} (h₁ : p + q = a) (h₂ : a + r = n)
    (h₃ : q + r = b) (h₄ : p + b = n) (x : H F₁ p) (y : H F₂ q) (z : H F₃ r) :
    P₂.cup h₂ (P₁.cup h₁ x y) z = P₄.cup h₄ x (P₃.cup h₃ y z) := by sorry
