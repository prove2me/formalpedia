-- Prove2me | Theorems.hex_b6.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_trace_exp_lie
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.trace_exp_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:33:04.230968+00:00
-- url     : https://prove2.me/theorems/b657d992-76ca-5c21-b6e0-ee9ed2e41ed2
-- title:
--   Lie Exponential Majorant: trace exp lie
-- statement:
--   The Lie Exponential Majorant construction uses the trace exp lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L178-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L178-L191

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open scoped Matrix.Norms.Operator

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.trace_exp_lie {k r : ℕ} {Y : Mat k r} (hY : Y ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r)) :
    trace (NormedSpace.exp Y) = ((2 * r + k + 1 : ℕ) : ℂ) := by sorry
