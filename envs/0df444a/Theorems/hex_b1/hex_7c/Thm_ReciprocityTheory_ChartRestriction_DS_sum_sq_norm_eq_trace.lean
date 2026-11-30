-- Prove2me | Theorems.hex_b1.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_sum_sq_norm_eq_trace
-- name    : ReciprocityTheory.ChartRestriction.DS.sum_sq_norm_eq_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:42.584399+00:00
-- url     : https://prove2.me/theorems/b17c2d17-ea97-53e6-9c8a-fb54c563b73e
-- title:
--   DS: sum sq norm eq trace
-- statement:
--   The DS construction uses the sum sq norm eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryA.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryA.lean#L21-L28

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_429215aeaf_15

theorem ReciprocityTheory.ChartRestriction.DS.sum_sq_norm_eq_trace (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = (trace (Aᴴ * A)).re := by sorry
