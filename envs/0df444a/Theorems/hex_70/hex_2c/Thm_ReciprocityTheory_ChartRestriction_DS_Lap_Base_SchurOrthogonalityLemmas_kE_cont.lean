-- Prove2me | Theorems.hex_70.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_kE_cont
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.kE_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:10:50.541183+00:00
-- url     : https://prove2.me/theorems/702cef77-4158-5db8-a8ff-677213fa2169
-- title:
--   Schur Orthogonality Lemmas: k E cont
-- statement:
--   The Schur Orthogonality Lemmas construction uses the k E cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/RootSumApply.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/RootSumApply.lean#L146-L153

import Definitions.hex_77.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqSmulHighestWeightOfIsWeight
import Definitions.hex_28.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RootSumApply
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Λ : Fin (2 * r + k + 1) → ℝ} (T : S7.KType ε Λ)

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.kE_cont : Continuous (kE k r) := by sorry
