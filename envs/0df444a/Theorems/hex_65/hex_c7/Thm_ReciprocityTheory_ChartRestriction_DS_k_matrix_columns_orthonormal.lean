-- Prove2me | Theorems.hex_65.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_k_matrix_columns_orthonormal
-- name    : ReciprocityTheory.ChartRestriction.DS.k_matrix_columns_orthonormal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:01:54.505499+00:00
-- url     : https://prove2.me/theorems/65c72c6f-6816-5072-9726-8b8c46803be2
-- title:
--   DS: k matrix columns orthonormal
-- statement:
--   The DS construction uses the k matrix columns orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PosSemidefWeightedInnerNonneg.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PosSemidefWeightedInnerNonneg.lean#L77-L80

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_83.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PosSemidefWeightedInnerNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped ComplexOrder Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.k_matrix_columns_orthonormal {ε : Fin n → Bool} (k : S7.KG ε) (e f : Fin n) :
    ∑ c, star (S7.toMK k c e) * S7.toMK k c f = if e = f then 1 else 0 := by sorry
