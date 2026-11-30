-- Prove2me | Theorems.hex_4a.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Giv_oc_q_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.oc_q_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:54:55.456769+00:00
-- url     : https://prove2.me/theorems/4a759b08-8b86-55ea-86f6-7f6466f7e724
-- title:
--   Giv: oc q bounds
-- statement:
--   The Giv construction uses the oc q bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L23-L35

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.oc_q_bounds {q : (Fin D → ℂ) → ℝ} (hq : ContDiffOn ℝ ∞ q (ball (0 : Fin D → ℂ) 2)) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ z ∈ ball (0 : Fin D → ℂ) (3 / 2), |q z| ≤ Q ∧ ‖fderiv ℝ q z‖ ≤ Q := by sorry
