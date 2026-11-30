-- Prove2me | Theorems.hex_b6.hex_01.Thm_PositivityTheory_Xgp_an_conj_regular_family_average
-- name    : PositivityTheory.Xgp.an_conj.regular_family_average
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:58.070877+00:00
-- url     : https://prove2.me/theorems/b6015ac3-65f4-5450-8693-9b69a270c12c
-- title:
--   an conj: regular family average
-- statement:
--   The an conj construction uses the regular family average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L251-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L251-L273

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

theorem PositivityTheory.Xgp.an_conj.regular_family_average {A : FinHolAtlas e X} {s : X → X → ℂ} {ph : X → ℝ} {f g : ℝ → X → ℝ}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (f t)) (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (g t))
    (h1 : IsRegFamilyC2 A s ph f) (h2 : IsRegFamilyC2 A s ph g) :
    IsRegFamilyC2 A s ph fun t y => (f t y + g t y) / 2 := by sorry
