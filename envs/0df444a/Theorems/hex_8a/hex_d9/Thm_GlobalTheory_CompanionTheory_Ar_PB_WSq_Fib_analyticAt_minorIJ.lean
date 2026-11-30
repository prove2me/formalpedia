-- Prove2me | Theorems.hex_8a.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_minorIJ
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_minorIJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:11.727602+00:00
-- url     : https://prove2.me/theorems/8ad90874-b9e5-572d-9762-d2f44a382cfd
-- title:
--   Fib: analytic At minor IJ
-- statement:
--   The Fib construction uses the analytic At minor IJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartSixth.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartSixth.lean#L27-L37

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_0e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifthStatement
import Definitions.hex_25.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoByTwoMinorGramIdentityStatement
import Definitions.hex_5f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonicStatement
import Definitions.hex_0e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChartStatement
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnipotentValueNeZeroStatement
import Definitions.hex_4a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZeroStatement
import Definitions.hex_bc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSixth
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

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_minorIJ {e N : ℕ} (A : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (z : Fin e → ℂ)
    (hA : ∀ r s, AnalyticAt ℂ (fun u => A u r s) z) (I J : Finset (Fin N)) :
    AnalyticAt ℂ (fun u => minorIJ (A u) I J) z := by sorry
