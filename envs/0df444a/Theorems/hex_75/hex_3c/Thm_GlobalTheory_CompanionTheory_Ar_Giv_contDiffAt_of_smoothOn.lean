-- Prove2me | Theorems.hex_75.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_contDiffAt_of_smoothOn
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:32:13.621834+00:00
-- url     : https://prove2.me/theorems/753ceb51-ac10-5ba0-9008-db05faade30e
-- title:
--   Giv: cont Diff At of smooth On
-- statement:
--   The Giv construction uses the cont Diff At of smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompChartEventuallyEq.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompChartEventuallyEq.lean#L42-L47

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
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
variable {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

theorem GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn {A : FinHolAtlas e X} {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : A.SmoothOn U f) (k : Fin A.n) {z : Fin e → ℂ} (hz : z ∈ (A.chart k).target)
    (hzU : (A.chart k).symm z ∈ U) : ContDiffAt ℝ ∞ (f ∘ (A.chart k).symm) z := by sorry
