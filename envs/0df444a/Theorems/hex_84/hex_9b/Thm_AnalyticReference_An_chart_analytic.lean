-- Prove2me | Theorems.hex_84.hex_9b.Thm_AnalyticReference_An_chart_analytic
-- name    : AnalyticReference.An.chart_analytic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:20:58.051713+00:00
-- url     : https://prove2.me/theorems/849b680b-60be-522b-abdb-967b533cca6f
-- title:
--   An: chart analytic
-- statement:
--   The An construction uses the chart analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ChartAnalytic.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ChartAnalytic.lean#L40-L43

import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_ef.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBoundStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_8b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChartStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_8d.hex_c9.Def_Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
open scoped ComplexOrder

theorem AnalyticReference.An.chart_analytic {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)} {n : ℕ}
    {Bd : Set ((Σ k, J k) → ℂ)} (χ : SncChart P n Bd) (q : Σ k, J k) : AnalyticAt ℂ (fun t => χ.γ t q) 0 := by sorry
