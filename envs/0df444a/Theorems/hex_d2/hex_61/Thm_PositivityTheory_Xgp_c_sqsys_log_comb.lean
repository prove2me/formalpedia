-- Prove2me | Theorems.hex_d2.hex_61.Thm_PositivityTheory_Xgp_c_sqsys_log_comb
-- name    : PositivityTheory.Xgp.c_sqsys.log_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:01.489702+00:00
-- url     : https://prove2.me/theorems/d261fb37-e44e-52e6-8c35-f9fe6aea8351
-- title:
--   c sqsys: log comb
-- statement:
--   The c sqsys construction uses the log comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCSqsys.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCSqsys.lean#L74-L77

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_82.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystemStatement
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_3e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersection
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
import Definitions.hex_66.hex_99.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSwap
import Definitions.hex_34.hex_71.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWSec
import Definitions.hex_34.hex_f4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_WCoZero
import Definitions.hex_f8.hex_1a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapAevalInt
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Definitions.hex_f3.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSqsys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d}
  {Cv : FlagCover M' M}

theorem PositivityTheory.Xgp.c_sqsys.log_comb {σ : Type} [Fintype σ] (A : σ → HermLine ι) (ε : σ → ℤ) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : Real.log ((combLine A ε).h z) = ∑ p, (ε p : ℝ) * Real.log ((A p).h z) := by sorry
