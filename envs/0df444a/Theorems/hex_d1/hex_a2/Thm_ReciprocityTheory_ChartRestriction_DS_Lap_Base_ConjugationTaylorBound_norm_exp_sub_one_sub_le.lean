-- Prove2me | Theorems.hex_d1.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_ConjugationTaylorBound_norm_exp_sub_one_sub_le
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.norm_exp_sub_one_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:32:01.831855+00:00
-- url     : https://prove2.me/theorems/d1a22533-6eea-5363-a94b-328f38823b2e
-- title:
--   Conjugation Taylor Bound: norm exp sub one sub le
-- statement:
--   The Conjugation Taylor Bound construction uses the norm exp sub one sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L13-L32

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
open scoped Nat
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.norm_exp_sub_one_sub_le (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by sorry
