-- Prove2me | Theorems.hex_cd.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_finalA_le_sup
-- name    : ReciprocityTheory.ChartRestriction.DS.finalA_le_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:58.647949+00:00
-- url     : https://prove2.me/theorems/cd027f87-ea03-5465-a980-b90611cd7922
-- title:
--   DS: final A le sup
-- statement:
--   The DS construction uses the final A le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FinalA.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FinalA.lean#L17-L60

import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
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
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.finalA_le_sup (hE : IsGlRep E) (hU : IsInfUnitary ε E) (G : Submodule ℂ M)
    (T : (Fin n → ℝ) → Submodule ℂ M) (hTk : ∀ μ, IsKStableSub ε E (T μ))
    (hTG : ∀ μ, ∀ w ∈ G, IsKHWVec ε E μ w → w ∈ T μ) (F : Finset (Fin n → ℝ)) :
    ∀ (m : ℕ) (W : Submodule ℂ M), Module.finrank ℂ W = m → FiniteDimensional ℂ W → W ≤ G →
      IsKStableSub ε E W → (∀ w ∈ W, w ≠ 0 → ∀ μ, IsKHWVec ε E μ w → μ ∈ F) → W ≤ F.sup T := by sorry
