-- Prove2me | Theorems.hex_cd.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_fibreSquare_atlas
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.fibreSquare_atlas
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:15:32.599189+00:00
-- url     : https://prove2.me/theorems/cd1b13d2-f5a4-56ef-b7be-0cb2b15e4cd1
-- title:
--   WMan: fibre Square atlas
-- statement:
--   The WMan construction uses the fibre Square atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsResolution.lean#L64-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsResolution.lean#L64-L165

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

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.fibreSquare_atlas : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∃ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (pr : RW.X → Rb.X), IsWAtlas M Rb τ a k₀ ca cb RW pr := by sorry
