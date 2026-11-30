-- Prove2me | Theorems.hex_52.hex_5a.Thm_ReciprocityTheory_L2DbarEstimates_F_exists_lintegral_compact_le
-- name    : ReciprocityTheory.L2DbarEstimates.F.exists_lintegral_compact_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:17:27.797069+00:00
-- url     : https://prove2.me/theorems/525a8c81-8689-52b8-b69d-8eb4a4dbe20a
-- title:
--   F: exists lintegral compact le
-- statement:
--   The F construction uses the exists lintegral compact le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L24-L53

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.exists_lintegral_compact_le (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (z : M → V n) (ψ : M → ℝ) (hψ : Continuous ψ)
    (K : Set M) (hK : IsCompact K) :
    ∃ c : ℝ, ∀ g : M → ℂ, ∫⁻ x in K, ‖g x‖ₑ ^ 2 ∂vol n z ≤ ENNReal.ofReal c * wint n z g ψ := by sorry
