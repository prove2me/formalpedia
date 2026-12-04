-- Prove2me | Theorems.hex_97.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_not_mem_mcPts_top
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.not_mem_mcPts_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:15:32.605842+00:00
-- url     : https://prove2.me/theorems/97b3cc4b-d0a3-5501-8e10-6295c860673a
-- title:
--   WMan: not mem mc Pts top
-- statement:
--   The WMan construction uses the not mem mc Pts top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsResolution.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsResolution.lean#L59-L62

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_f9.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecond
import Definitions.hex_9e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsOrbitChartProjectiveLine
import Definitions.hex_54.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductChartsStatement
import Definitions.hex_b4.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDimensionIndexEquivStatement
import Definitions.hex_bf.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSectionStatement
import Definitions.hex_b9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBaseChartAtGoodPointStatement
import Definitions.hex_b4.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrbitChartTransitionAnalyticStatement
import Definitions.hex_3e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFromOrbitChartsStatement
import Definitions.hex_c7.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirstStatement
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_37.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFifthStatement
import Definitions.hex_6e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSixthStatement
import Definitions.hex_fd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventhStatement
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartEighthStatement
import Definitions.hex_e5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinthStatement
import Definitions.hex_5f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithmeticHeightStatement
import Definitions.hex_46.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsResolution
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top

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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
open GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.not_mem_mcPts_top {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (z : (Σ k, ι k) → ℂ) :
    z ∉ mcPts (⊤ : Ideal (MRing ι)) := by sorry
