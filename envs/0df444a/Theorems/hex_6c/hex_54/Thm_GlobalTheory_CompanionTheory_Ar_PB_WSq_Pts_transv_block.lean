-- Prove2me | Theorems.hex_6c.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_transv_block
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts.transv_block
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:10:13.619214+00:00
-- url     : https://prove2.me/theorems/6c546881-b1d9-531e-8392-ed92985cf2b6
-- title:
--   Pts: transv block
-- statement:
--   The Pts construction uses the transv block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogPeriodStatement.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogPeriodStatement.lean#L76-L80

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_6f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalMinorsBlockTriangularStatement
import Definitions.hex_f9.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorizationOfNearTriangularStatement
import Definitions.hex_f1.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NearTriangularOfStepConditionsStatement
import Definitions.hex_2c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutationStatement
import Definitions.hex_7a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagElementaryTwistStatement
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Pts.transv_block {R : Type} [CommRing R] {ca cb : Fin N} (hS : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j)) (t : R) :
    IsBlockDiag j (1 + Matrix.single cb ca t) := by sorry
