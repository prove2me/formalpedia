-- Prove2me | Theorems.hex_bd.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_graph_submodule
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_graph_submodule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:40:22.227131+00:00
-- url     : https://prove2.me/theorems/bdcf61b8-b0dc-4af1-867d-d35c2b74e016
-- title:
--   HW: highest weight graph submodule
-- statement:
--   The HW construction uses the highest weight graph submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/ParthasarathyTensorMatrix.lean#L38-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/ParthasarathyTensorMatrix.lean#L38-L141

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_graph_submodule {E : Fin n → Fin n → Module.End ℂ P} {F : Fin n → Fin n → Module.End ℂ M}
    (hE : KRel ε E) (hEu : KUnit ε E) (hF : KRel ε F) {Λ : Fin n → ℝ} {V : Submodule ℂ M}
    (hV : IsKIrrHW ε F Λ V) {x0 : P} (hx0 : KHighest ε E Λ x0) (hx00 : x0 ≠ 0) {w : M} (hwV : w ∈ V)
    (hw0 : w ≠ 0) (hw : IsKHWVec ε F Λ w) :
    ∃ Γ : Submodule ℂ (P × M), (∀ a b, ε a = ε b → ∀ y ∈ Γ, prodEndomorphismFamily E F a b y ∈ Γ) ∧
      (∀ y : P, ∃ v, (y, v) ∈ Γ) ∧ (∀ v, ((0 : P), v) ∈ Γ → v = 0) ∧ (∀ y ∈ Γ, y.2 ∈ V) ∧ (x0, w) ∈ Γ := by sorry
