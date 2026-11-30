-- Prove2me | Theorems.hex_61.hex_63.Thm_PositivityTheory_Xgp_an_conj_smoothOn_pull
-- name    : PositivityTheory.Xgp.an_conj.smoothOn_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:52.369142+00:00
-- url     : https://prove2.me/theorems/61634b03-dc32-56ca-930d-356592154c4f
-- title:
--   an conj: smooth On pull
-- statement:
--   The an conj construction uses the smooth On pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L55-L66

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_47.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smoothOn_pull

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

theorem PositivityTheory.Xgp.an_conj.smoothOn_pull {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (ha : Anti A c)
    {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : A.SmoothOn U f) : A.SmoothOn (c ⁻¹' U) (f ∘ c) := by sorry
