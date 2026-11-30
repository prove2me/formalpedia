-- Prove2me | Theorems.hex_62.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_norm_lc
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.norm_lc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T09:41:29.948879+00:00
-- url     : https://prove2.me/theorems/62e2887d-9f55-4c4d-a6ae-6fc046eb0055
-- title:
--   KType Isomorphism: norm lc
-- statement:
--   The KType Isomorphism construction uses the norm lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivA.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivA.lean#L23-L26

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_4a.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivA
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
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
variable {ι : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.norm_lc (y₁ : ι → H₁) (y₂ : ι → H₂)
    (hI : ∀ i j, inner ℂ (y₂ i) (y₂ j) = inner ℂ (y₁ i) (y₁ j)) (f : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ y₂ f‖ = ‖Finsupp.linearCombination ℂ y₁ f‖ := by sorry
