-- Prove2me | Theorems.hex_66.hex_e2.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_polyMax_le_pmo
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.polyMax_le_pmo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:50.247209+00:00
-- url     : https://prove2.me/theorems/66e2269f-2055-4702-a782-5ecf69514310
-- title:
--   Regular Chart Scaling: poly Max le pmo
-- statement:
--   The Regular Chart Scaling construction uses the poly Max le pmo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L100-L116

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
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
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.polyMax_le_pmo (hub : ∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, u x ≤ C₅)
    {w : (Fin D → ℂ) → ℝ} {κ : ℝ}
    (hW3 : ∀ x ∈ ball (0 : Fin D → ℂ) R, ∀ δ > 0, ∃ y ∈ ball (0 : Fin D → ℂ) R \ coordDiv S,
        dist y x < δ ∧ w x ≤ max (u y) (-κ) + δ)
    {z : Fin D → ℂ} {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') (hsR : closedBall z s' ⊆ ball 0 R) :
    polyMax w z s ≤ max (pmoff S u z s') (-κ) := by sorry
