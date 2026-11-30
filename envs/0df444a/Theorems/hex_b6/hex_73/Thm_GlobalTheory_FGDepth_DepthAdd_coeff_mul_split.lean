-- Prove2me | Theorems.hex_b6.hex_73.Thm_GlobalTheory_FGDepth_DepthAdd_coeff_mul_split
-- name    : GlobalTheory.FGDepth.DepthAdd.coeff_mul_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:11:24.821932+00:00
-- url     : https://prove2.me/theorems/b673f693-41d3-517a-a3c9-6640ef6a3c1d
-- title:
--   Depth Add: coeff mul split
-- statement:
--   The Depth Add construction uses the coeff mul split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L147-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L147-L177

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}

theorem GlobalTheory.FGDepth.DepthAdd.coeff_mul_split {T : Set σ} {A B : MvPowerSeries σ C} (hA : SuppIn T A)
    (hB : SuppIn Tᶜ B) {α₁ α₂ : σ →₀ ℕ} (h₁ : ∀ y ∈ α₁.support, y ∈ T)
    (h₂ : ∀ y ∈ α₂.support, y ∉ T) :
    coeff (α₁ + α₂) (A * B) = coeff α₁ A * coeff α₂ B := by sorry
