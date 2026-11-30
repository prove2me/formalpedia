-- Prove2me | Theorems.hex_85.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_exists_good_moll
-- name    : ReciprocityTheory.ChartRestriction.DS.exists_good_moll
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:33:37.888573+00:00
-- url     : https://prove2.me/theorems/8565e6bf-b514-4179-98ba-ee4a48ba8e5b
-- title:
--   DS: exists good moll
-- statement:
--   The DS construction uses the exists good moll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryB.lean#L148-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryB.lean#L148-L225

import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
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
open scoped ContDiff Convolution
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_14
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] arbMS
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_64

theorem ReciprocityTheory.ChartRestriction.DS.exists_good_moll (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    ∃ α : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ IsAdKInv ε α ∧
      ∀ w ∈ S, ‖opConv ε σ α w - w‖ ≤ ‖w‖ / 2 := by sorry
