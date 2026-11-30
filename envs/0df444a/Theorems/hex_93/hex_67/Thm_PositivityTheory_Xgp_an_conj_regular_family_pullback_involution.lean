-- Prove2me | Theorems.hex_93.hex_67.Thm_PositivityTheory_Xgp_an_conj_regular_family_pullback_involution
-- name    : PositivityTheory.Xgp.an_conj.regular_family_pullback_involution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:56.741251+00:00
-- url     : https://prove2.me/theorems/9367e8b4-f25d-5371-a2c1-fe0208854f09
-- title:
--   an conj: regular family pullback involution
-- statement:
--   The an conj construction uses the regular family pullback involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L150-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L150-L223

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

theorem PositivityTheory.Xgp.an_conj.regular_family_pullback_involution {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (ha : Anti A c) {s : X → X → ℂ}
    (hV : IsOpen (bdry s)ᶜ) (hb : ∀ y, c y ∈ bdry s ↔ y ∈ bdry s) {ph : X → ℝ} {phT : ℝ → X → ℝ}
    (hph : ∀ y ∉ bdry s, ph (c y) = ph y) (hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (phT t))
    (hC : IsRegFamilyC2 A s ph phT) : IsRegFamilyC2 A s ph fun t => phT t ∘ c := by sorry
