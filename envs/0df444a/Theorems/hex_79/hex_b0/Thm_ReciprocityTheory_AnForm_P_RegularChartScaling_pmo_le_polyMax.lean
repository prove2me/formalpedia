-- Prove2me | Theorems.hex_79.hex_b0.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_le_polyMax
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_le_polyMax
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:46:04.887806+00:00
-- url     : https://prove2.me/theorems/79b0e641-264c-47bd-af2e-f11bfed828cc
-- title:
--   Regular Chart Scaling: pmo le poly Max
-- statement:
--   The Regular Chart Scaling construction uses the pmo le poly Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L94-L98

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

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_le_polyMax {w : (Fin D → ℂ) → ℝ} (hw : UpperSemicontinuousOn w (ball 0 R))
    (hwu : ∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, u x ≤ w x) {z : Fin D → ℂ} {s : ℝ}
    (hs : 0 < s) (hsR : closedBall z s ⊆ ball 0 R) :
    pmoff S u z s ≤ polyMax w z s := by sorry
