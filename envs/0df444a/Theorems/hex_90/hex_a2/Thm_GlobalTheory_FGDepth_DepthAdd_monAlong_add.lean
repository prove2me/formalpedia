-- Prove2me | Theorems.hex_90.hex_a2.Thm_GlobalTheory_FGDepth_DepthAdd_monAlong_add
-- name    : GlobalTheory.FGDepth.DepthAdd.monAlong_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:10:55.168995+00:00
-- url     : https://prove2.me/theorems/90a22bb4-6e04-59d9-bed3-e937b4ecd3e1
-- title:
--   Depth Add: mon Along add
-- statement:
--   The Depth Add construction uses the mon Along add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L237-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L237-L240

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
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)}
  {κ : Type} [Fintype κ] {d : κ → ℕ} (G : ∀ b, LogFGL v (d b)) {ι : κ → Type}
  [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)

theorem GlobalTheory.FGDepth.DepthAdd.monAlong_add (γ₁ γ₂ : (Σ b, Fin (d b)) →₀ ℕ) :
    monAlong G u (γ₁ + γ₂) = monAlong G u γ₁ * monAlong G u γ₂ := by sorry
