-- Prove2me | Theorems.hex_4a.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_onb_expand_vector_inner
-- name    : ReciprocityTheory.ChartRestriction.DS.onb_expand_vector_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:01:56.120976+00:00
-- url     : https://prove2.me/theorems/4a4d0370-6c4f-504e-83a8-da58c0591ad7
-- title:
--   DS: onb expand vector inner
-- statement:
--   The DS construction uses the onb expand vector inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PosSemidefWeightedInnerNonneg.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PosSemidefWeightedInnerNonneg.lean#L57-L65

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

theorem ReciprocityTheory.ChartRestriction.DS.onb_expand_vector_inner {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (ι₀ : E →ₗ[ℂ] (Fin n → V)) (z : Fin n → V) (y : E) :
    ∑ i, starRingEnd ℂ (ob2SI (ι₀ (b i)) z) * inner ℂ (b i) y = ob2SI z (ι₀ y) := by sorry
