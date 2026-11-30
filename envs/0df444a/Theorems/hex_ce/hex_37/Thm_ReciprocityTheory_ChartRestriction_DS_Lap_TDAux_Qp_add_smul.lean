-- Prove2me | Theorems.hex_ce.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_Qp_add_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.Qp_add_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:58.254805+00:00
-- url     : https://prove2.me/theorems/ce37b3af-c21f-54ad-a231-f09409920af6
-- title:
--   TDAux: Qp add smul
-- statement:
--   The TDAux construction uses the Qp add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L106-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L106-L121

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.Qp_add_smul {σ : Mat k r → (H →L[ℂ] H)} {x₀ : Mat k r} {w : H} {a : ℝ} {m₁ m₂ : H} (c : ℂ)
    (h₁ : Qp ε σ x₀ w a m₁) (h₂ : Qp ε σ x₀ w a m₂) : Qp ε σ x₀ w a (m₁ + c • m₂) := by sorry
