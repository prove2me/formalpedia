-- Prove2me | Theorems.hex_96.hex_8a.Thm_PositivityTheory_Xgp_an_conj_tu_avg
-- name    : PositivityTheory.Xgp.an_conj.tu_avg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:56.733194+00:00
-- url     : https://prove2.me/theorems/968aea44-1586-532d-a1c8-895bb7709931
-- title:
--   an conj: tu avg
-- statement:
--   The an conj construction uses the tu avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L225-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L225-L240

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.Xgp.an_conj.tu_avg {α F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : ℝ → α → F} {l : α → F} {K : Set α}
    (hf : TendstoUniformlyOn f l (𝓝[>] 0) K) (hg : TendstoUniformlyOn g l (𝓝[>] 0) K)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ K, h t y = (1 / 2 : ℝ) • (f t y + g t y)) :
    TendstoUniformlyOn h l (𝓝[>] 0) K := by sorry
