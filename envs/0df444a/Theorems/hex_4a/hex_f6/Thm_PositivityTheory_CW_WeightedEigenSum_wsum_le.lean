-- Prove2me | Theorems.hex_4a.hex_f6.Thm_PositivityTheory_CW_WeightedEigenSum_wsum_le
-- name    : PositivityTheory.CW.WeightedEigenSum.wsum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:51:00.02222+00:00
-- url     : https://prove2.me/theorems/4af682dd-99dc-47bf-8310-990d9fb38678
-- title:
--   Weighted Eigen Sum: wsum le
-- statement:
--   The Weighted Eigen Sum construction uses the wsum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KFiniteInclusion.lean#L25-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KFiniteInclusion.lean#L25-L64

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
import Definitions.hex_b3.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_KFiniteInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.WeightedEigenSum

theorem PositivityTheory.CW.WeightedEigenSum.wsum_le {ι : Type} (μ : ι → ℝ) (hnn : ∀ i, 0 ≤ μ i) (hfin : ∀ R : ℝ, {i | μ i ≤ R}.Finite)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℕ) (hs : 1 ≤ s) (K : ℝ)
    (hS : ∀ (R : ℝ) (S : Finset ι), (∀ i, i ∈ S ↔ μ i < R) → ∑ i ∈ S, phiR s R (μ i) * a i ≤ K ^ 2)
    (T : Finset ι) : ∑ i ∈ T, ((1 + μ i) ^ s)⁻¹ * a i ≤ K ^ 2 := by sorry
