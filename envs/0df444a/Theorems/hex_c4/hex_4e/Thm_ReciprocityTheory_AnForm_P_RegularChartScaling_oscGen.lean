-- Prove2me | Theorems.hex_c4.hex_4e.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_oscGen
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.oscGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:32.521053+00:00
-- url     : https://prove2.me/theorems/c44e710a-9461-4918-a280-2e0295dba711
-- title:
--   Regular Chart Scaling: osc Gen
-- statement:
--   The Regular Chart Scaling construction uses the osc Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartC.lean#L33-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartC.lean#L33-L201

import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.oscGen {S : Finset (Fin D)} (m : Fin D → ℕ) {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}
    (hR2 : R ≤ 2) (hR : 5 / 4 < R)
    (hc : ContinuousOn u (ball 0 R \ coordDiv S)) (hp : IsPsh (ball 0 R \ coordDiv S) u)
    (hb : ∀ z ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, -C₅ * Real.log (rLoc S m z) ≤ u z ∧ u z ≤ C₅)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ C ℓ₀ : ℝ, 1 ≤ C ∧ ∀ t, 0 < t → ℓ₀ ≤ Real.log (1 / t) →
      Real.exp 1 ≤ Real.log (1 / t) ∧ C₁ * t ≤ (R - 5 / 4) / 2 ∧
      ∀ z ∈ ball (0 : Fin D → ℂ) (5 / 4),
        -C * Real.log (Real.log (1 / t)) ≤ pmoff S u z (t / (8 * C₁)) ∧
        pmoff S u z (C₁ * t) - pmoff S u z (t / (4 * C₁)) ≤ epsT C t := by sorry
