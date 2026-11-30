-- Prove2me | Theorems.hex_7c.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_StepW_PshW_detFac_ne_zero__a5edad59e425
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_StepW_PshW_detFac_ne_zero__a5edad59e425
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:02.717774+00:00
-- url     : https://prove2.me/theorems/7c80195a-586e-5297-be25-9a403f5eb3ec
-- title:
--   P2 M Global Theory Companion Theory Ar PB Step W Psh W det Fac ne zero  a5edad59e425: P2 M Global Theory Companion Theory Ar PB Step W Psh W det Fac ne zero  a5edad59e425
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Step W Psh W det Fac ne zero  a5edad59e425 construction uses the P2 M Global Theory Companion Theory Ar PB Step W Psh W det Fac ne zero  a5edad59e425 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackSecond.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackSecond.lean#L118-L128

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecompositionStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_51.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviFormStatement
import Definitions.hex_41.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.PshW
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_StepW_PshW_detFac_ne_zero__a5edad59e425 {N j : ℕ} (hj : j ≤ N) (i : Fin N) {H : Matrix (Fin N) (Fin N) ℂ}
    (hb : IsBlockDiag j H) (hd : H.det ≠ 0) : detFac j i H ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«StepW».«PshW».«detFac_ne_zero'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_StepW_PshW_detFac_ne_zero__a5edad59e425
