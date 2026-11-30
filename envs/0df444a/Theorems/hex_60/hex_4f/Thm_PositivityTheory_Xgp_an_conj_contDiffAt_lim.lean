-- Prove2me | Theorems.hex_60.hex_4f.Thm_PositivityTheory_Xgp_an_conj_contDiffAt_lim
-- name    : PositivityTheory.Xgp.an_conj.contDiffAt_lim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:25.590129+00:00
-- url     : https://prove2.me/theorems/604f4838-d719-5f6a-8490-e8bbe8794434
-- title:
--   an conj: cont Diff At lim
-- statement:
--   The an conj construction uses the cont Diff At lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L127-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L127-L148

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

theorem PositivityTheory.Xgp.an_conj.contDiffAt_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {f : ℝ → E → ℝ} {g : E → ℝ} (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, ContDiffAt ℝ ∞ (f t) z)
    (h0 : TendstoLocallyUniformlyOn f g (𝓝[>] 0) U)
    (h1 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (f t)) (fderiv ℝ g) (𝓝[>] 0) U)
    (h2 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t))) (fderiv ℝ (fderiv ℝ g)) (𝓝[>] 0) U)
    {z : E} (hz : z ∈ U) : ContDiffAt ℝ 2 g z := by sorry
