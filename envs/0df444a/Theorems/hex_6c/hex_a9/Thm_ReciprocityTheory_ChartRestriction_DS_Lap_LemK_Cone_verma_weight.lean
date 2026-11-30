-- Prove2me | Theorems.hex_6c.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_verma_weight
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.verma_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:33.716145+00:00
-- url     : https://prove2.me/theorems/6ca99dd3-afe3-5d55-908d-98e37ff20da0
-- title:
--   Cone: verma weight
-- statement:
--   The Cone construction uses the verma weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L126-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L126-L139

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.verma_weight (EM : Fin n → Fin n → Module.End ℂ MM) (hEM : IsGlRep EM) (φ : MM) (ν : Fin n → ℝ)
    (hlow : ∀ a b, b < a → EM a b φ = 0) (hwt : ∀ a, EM a a φ = ((ν a : ℝ) : ℂ) • φ)
    (hgen : genSub EM (Submodule.span ℂ {φ}) = ⊤) {μ : Fin n → ℝ} {x : MM} (hx0 : x ≠ 0)
    (hx : ∀ a, EM a a x = ((μ a : ℝ) : ℂ) • x) : InRootCone (μ - ν) := by sorry
