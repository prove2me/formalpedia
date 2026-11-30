-- Prove2me | Theorems.hex_b4.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_exactLine_not_mem_mcPts_top
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.exactLine_not_mem_mcPts_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:26:38.691261+00:00
-- url     : https://prove2.me/theorems/b4131d7b-953f-5db2-98f9-dc8885bf155f
-- title:
--   Fib: exact Line not mem mc Pts top
-- statement:
--   The Fib construction uses the exact Line not mem mc Pts top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticOrbitOffBoundary.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticOrbitOffBoundary.lean#L26-L30

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_df.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbitStatement
import Definitions.hex_08.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticOrbitOffBoundary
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.exactLine_not_mem_mcPts_top (z : (Σ k, ι k) → ℂ) : z ∉ mcPts (⊤ : Ideal (MRing ι)) := by sorry
