-- Prove2me | Theorems.hex_b3.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_chart_data
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Compare.chart_data
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:01.654478+00:00
-- url     : https://prove2.me/theorems/b3ebdfdb-60cd-5680-832e-1ed282a4007a
-- title:
--   Compare: chart data
-- statement:
--   The Compare construction uses the chart data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L112-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L112-L216

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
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
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling

theorem GlobalTheory.CompanionTheory.Ar.Giv.Compare.chart_data {e : ℕ} {X : Type} [TopologicalSpace X] (A B : FinHolAtlas e X)
    (L th : LocPot X) (s : X → X → ℂ) (ph : X → ℝ) (C₅ M : ℝ) (j : Fin B.n) (xj : X)
    (S : Finset (Fin e)) (m : Fin e → ℕ) (hAB : A.Compatible B)
    (h2 : closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (hU : (B.chart j).source ⊆ th.U xj) (hle : ∀ y, logNormSec L s y ≤ 0)
    (hcl : IsClosed (bdry s))
    (hS : ∀ y ∈ (B.chart j).target, ((B.chart j).symm y ∈ bdry s ↔ ∃ i ∈ S, y i = 0))
    (hM : ∀ y ∈ closedBall (0 : Fin e → ℂ) 2, (B.chart j).symm y ∉ bdry s →
      |rW L s ((B.chart j).symm y) - rLoc S m y| ≤ M)
    (hW : IsSingWeight A L s th ph C₅) :
    ContinuousOn (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z))
        (ball 0 2 \ ReciprocityTheory.AnForm.A.coordDiv S) ∧
      ReciprocityTheory.AnForm.A.IsPsh (ball 0 2 \ ReciprocityTheory.AnForm.A.coordDiv S)
        (fun z => th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z)) ∧
      ∃ C : ℝ, ∀ z ∈ ball (0 : Fin e → ℂ) 2 \ ReciprocityTheory.AnForm.A.coordDiv S,
        -C * Real.log (rLoc S m z) ≤ th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z) ∧
        th.φ xj ((B.chart j).symm z) + ph ((B.chart j).symm z) ≤ C := by sorry
