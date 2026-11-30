-- Prove2me | Theorems.hex_d0.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_minimal_kStable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_minimal_kStable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:48:44.45174+00:00
-- url     : https://prove2.me/theorems/d09632ca-a29a-4ce3-b171-0c52d11f32c6
-- title:
--   Lem K: exists minimal k Stable
-- statement:
--   The Lem K construction uses the exists minimal k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L215-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L215-L231

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_minimal_kStable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool}
    {A : Fin n → Fin n → Module.End ℂ X} {S : Submodule ℂ X} (hfd : FiniteDimensional ℂ S)
    (hS : IsKStableSub ε A S) (hne : S ≠ ⊥) :
    ∃ W ≤ S, W ≠ ⊥ ∧ IsKStableSub ε A W ∧
      ∀ W' : Submodule ℂ X, W' ≤ W → IsKStableSub ε A W' → W' = ⊥ ∨ W' = W := by sorry
