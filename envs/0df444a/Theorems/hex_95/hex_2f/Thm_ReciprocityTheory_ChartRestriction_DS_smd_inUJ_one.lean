-- Prove2me | Theorems.hex_95.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_one
-- name    : ReciprocityTheory.ChartRestriction.DS.smd_inUJ_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:06:18.019265+00:00
-- url     : https://prove2.me/theorems/952faf34-4956-51a3-af58-79933da30d80
-- title:
--   DS: smd in UJ one
-- statement:
--   The DS construction uses the smd in UJ one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothDefs.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothDefs.lean#L49-L50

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

theorem ReciprocityTheory.ChartRestriction.DS.smd_inUJ_one : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
