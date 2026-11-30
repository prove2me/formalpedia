-- Prove2me | Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_image_weights_in_root_cone
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_weights_in_root_cone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:46.646953+00:00
-- url     : https://prove2.me/theorems/b1e63291-b68c-5b9f-81a1-3ef6f9edc334
-- title:
--   Lem K: image weights in root cone
-- statement:
--   The Lem K construction uses the image weights in root cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsCommutingProjectionImage.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsCommutingProjectionImage.lean#L71-L87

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_weights_in_root_cone (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hVfd : FiniteDimensional ℂ V)
    (hVk : IsKStableSub ε E V)
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensVd E a b f) = EN a b (φ f))
    {Λ : Fin n → ℝ}
    (hK2 : ∀ (μ : Fin n → ℝ) (f : Fin n → M), f ∈ Xs (eeVd E) (genSub E V) θ → f ≠ 0 →
      IsKHWVec ε (tensVd E) μ f → InRootCone (μ - Λ))
    {μ : Fin n → ℝ} {y : N} (hy : y ∈ (Xs (eeVd E) (genSub E V) θ).map φ) (hy0 : y ≠ 0)
    (hμ : IsKHWVec ε EN μ y) : InRootCone (μ - Λ) := by sorry
