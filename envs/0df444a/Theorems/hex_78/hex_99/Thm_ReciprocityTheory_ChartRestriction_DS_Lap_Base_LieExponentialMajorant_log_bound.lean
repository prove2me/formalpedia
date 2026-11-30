-- Prove2me | Theorems.hex_78.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_log_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.log_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:32:55.144941+00:00
-- url     : https://prove2.me/theorems/78991be8-e080-5889-8eef-5e8365ecf3be
-- title:
--   Lie Exponential Majorant: log bound
-- statement:
--   The Lie Exponential Majorant construction uses the log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L73-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L73-L146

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.log_bound (D : ℝ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s a y : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ y →
    a ≤ 4 * s * Real.exp (2 * Real.sqrt s) → y ≤ D ^ 2 * a * (1 + Real.sqrt a) ^ (2 * m) →
    Real.log (1 + y) ≤ A * min s (Real.sqrt s) := by sorry
