-- Prove2me | Theorems.hex_9e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_congr_of_eq_on_UJset
-- name    : ReciprocityTheory.ChartRestriction.DS.toL2_congr_of_eq_on_UJset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:54:18.951032+00:00
-- url     : https://prove2.me/theorems/9ef71f24-4879-57e9-a8c5-d73974b753e6
-- title:
--   DS: to L2 congr of eq on UJset
-- statement:
--   The DS construction uses the to L2 congr of eq on UJset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaC.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaC.lean#L105-L115

import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_e4.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.toL2_congr_of_eq_on_UJset {ε : Fin n → Bool} {F F' : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h : ∀ g ∈ UJset ε, F g = F' g) : toL2 ε F = toL2 ε F' := by sorry
