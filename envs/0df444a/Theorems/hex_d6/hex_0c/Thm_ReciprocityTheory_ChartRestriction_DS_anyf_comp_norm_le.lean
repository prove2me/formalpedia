-- Prove2me | Theorems.hex_d6.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_anyf_comp_norm_le
-- name    : ReciprocityTheory.ChartRestriction.DS.anyf_comp_norm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:10.954295+00:00
-- url     : https://prove2.me/theorems/d60c3971-7731-55e0-baa3-5c8262d85599
-- title:
--   DS: anyf comp norm le
-- statement:
--   The DS construction uses the anyf comp norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/RangeDatumEmbedding.lean#L44-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/RangeDatumEmbedding.lean#L44-L63

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem ReciprocityTheory.ChartRestriction.DS.anyf_comp_norm_le (j : V →L[ℂ] H) (hj : ∀ v, ‖j v‖ = ‖v‖) (E A : H →L[ℂ] H) (S : Submodule ℂ H)
    (hE : Formalism.MainNotions.S.IsOrthProjOnto E S) (hS : LinearMap.range (j : V →ₗ[ℂ] H) = S) :
    ‖E.comp (A.comp E)‖ ≤ ‖(ContinuousLinearMap.adjoint j).comp (A.comp j)‖ := by sorry
