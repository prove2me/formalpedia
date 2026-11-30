-- Prove2me | Theorems.hex_69.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_image_eigenspace_K_finite
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_eigenspace_K_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:55.199448+00:00
-- url     : https://prove2.me/theorems/696c429d-ac90-59e7-95b1-4ae483b46bdc
-- title:
--   Lem K: image eigenspace K finite
-- statement:
--   The Lem K construction uses the image eigenspace K finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsCommutingProjectionImage.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsCommutingProjectionImage.lean#L58-L69

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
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
variable {ε : Fin n → Bool} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
  {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {EN : Fin n → Fin n → Module.End ℂ N}
  {φ : (Fin n → M) →ₗ[ℂ] N} {θ : ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_eigenspace_K_finite (hE : IsGlRep E) (hVfd : FiniteDimensional ℂ V) (hVk : IsKStableSub ε E V)
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensVd E a b f) = EN a b (φ f))
    {y : N} (hy : y ∈ (Xs (eeVd E) (genSub E V) θ).map φ) :
    ∃ T : Submodule ℂ N, T ≤ (Xs (eeVd E) (genSub E V) θ).map φ ∧ FiniteDimensional ℂ T ∧
      IsKStableSub ε EN T ∧ y ∈ T := by sorry
