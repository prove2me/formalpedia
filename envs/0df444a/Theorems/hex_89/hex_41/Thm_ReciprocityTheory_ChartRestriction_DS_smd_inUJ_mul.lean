-- Prove2me | Theorems.hex_89.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.smd_inUJ_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:02:41.96706+00:00
-- url     : https://prove2.me/theorems/89418e35-4262-40cf-a48f-639aa47a5163
-- title:
--   DS: smd in UJ mul
-- statement:
--   The DS construction uses the smd in UJ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothDefs.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothDefs.lean#L52-L57

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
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
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open scoped ContDiff
variable {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.smd_inUJ_mul {g k : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) (hk : inUJ ε k) :
    inUJ ε (g * k) := by sorry
