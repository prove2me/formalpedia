-- Prove2me | Theorems.hex_49.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_kirrPs_le
-- name    : ReciprocityTheory.ChartRestriction.DS.kirrPs_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:27:39.487339+00:00
-- url     : https://prove2.me/theorems/49d39a14-8e15-4e55-abd2-602d335c51ac
-- title:
--   DS: kirr Ps le
-- statement:
--   The DS construction uses the kirr Ps le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/KhwWeightEqOfIrr.lean#L143-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/KhwWeightEqOfIrr.lean#L143-L174

import Definitions.hex_3b.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasValK
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool}
  {A : Fin n → Fin n → Module.End ℂ X} {Λ : Fin n → ℝ} {V : Submodule ℂ X}

theorem ReciprocityTheory.ChartRestriction.DS.kirrPs_le (hA : IsGlRep A) (hV : IsKIrrHW ε A Λ V) {u : X} (hu : u ∈ V) (hu0 : u ≠ 0)
    {ν : Fin n → ℝ} (hν : IsKHWVec ε A ν u) {w : X} (hw : w ∈ V) (hw0 : w ≠ 0) {μ : Fin n → ℝ}
    (hμ : ∀ a, A a a w = (μ a : ℂ) • w) (k : ℕ) : kirrPs k μ ≤ kirrPs k ν := by sorry
