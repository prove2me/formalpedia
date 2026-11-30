-- Prove2me | Theorems.hex_58.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_first
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.chartScale_mul_first
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:55:51.877375+00:00
-- url     : https://prove2.me/theorems/58f41bca-e17a-5662-8c71-749378926839
-- title:
--   Giv: chart Scale mul first
-- statement:
--   The Giv construction uses the chart Scale mul first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L187-L192

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (v u : T)

theorem GlobalTheory.CompanionTheory.Ar.Giv.chartScale_mul_first (ω : 𝓞 K) {c : T → ℤ}
    (hc : latCombo b' c = algebraMap (𝓞 K) K ω • (b' v : Fin i → K)) :
    chartScale b' a v u ω * excChartMap b' a v u (graphFirst v) = excChartMap b' a v u (graphFirstForm c) := by sorry
