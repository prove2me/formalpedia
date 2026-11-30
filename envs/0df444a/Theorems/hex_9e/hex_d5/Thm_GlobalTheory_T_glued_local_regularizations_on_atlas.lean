-- Prove2me | Theorems.hex_9e.hex_d5.Thm_GlobalTheory_T_glued_local_regularizations_on_atlas
-- name    : GlobalTheory.T.glued_local_regularizations_on_atlas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:46:08.261868+00:00
-- url     : https://prove2.me/theorems/9ed53ff5-3121-5364-ab7e-17d0faaeb30c
-- title:
--   T: glued local regularizations on atlas
-- statement:
--   The T construction uses the glued local regularizations on atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlasStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlasStatement.lean#L10-L11

import Mathlib
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_84.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlasStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glued_local_regularizations_on_atlas : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : FinHolAtlas e X) (L th : LocPot X) (s : X → X → ℂ) (ph : X → ℝ) (C₅ M : ℝ) (x : Fin B.n → X) (S : Fin B.n → Finset (Fin e)) (m : Fin B.n → Fin e → ℕ), A.Compatible B → (∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) → (∀ j, (B.chart j).source ⊆ th.U (x j)) → (∀ y, logNormSec L s y ≤ 0) → IsClosed (bdry s) → (∀ j, ∀ y ∈ (B.chart j).target, ((B.chart j).symm y ∈ bdry s ↔ ∃ i ∈ S j, y i = 0)) → (∀ j, ∀ y ∈ closedBall (0 : Fin e → ℂ) 2, (B.chart j).symm y ∉ bdry s → |rW L s ((B.chart j).symm y) - rLoc (S j) (m j) y| ≤ M) → IsSingWeight A L s th ph C₅ → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |(polyMaxOff (S j) (fun z => th.φ (x j) ((B.chart j).symm z) + ph ((B.chart j).symm z)) (B.chart j y) t - th.φ (x j) y) - (polyMaxOff (S k) (fun z => th.φ (x k) ((B.chart k).symm z) + ph ((B.chart k).symm z)) (B.chart k y) t - th.φ (x k) y)| ≤ epsT C t := by sorry
