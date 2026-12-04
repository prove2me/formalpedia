-- Prove2me | Theorems.hex_97.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_PB_agreeRate_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.PB.agreeRate_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:37.060917+00:00
-- url     : https://prove2.me/theorems/977ed976-5235-5167-81b1-048704607628
-- title:
--   PB: agree Rate nonneg
-- statement:
--   The PB construction uses the agree Rate nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AgreementPositive.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AgreementPositive.lean#L28-L32

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_97.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBoundStatement
import Definitions.hex_8b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionDifferenceTelescopingIntegralStatement
import Definitions.hex_bd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TendstoLimUnderOfCauchyRate
import Definitions.hex_72.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LimRateMulLogSqLe
import Definitions.hex_64.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbsCoeffProdXLeOne
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.agreeRate_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ agreeRate (Real.exp (-(s ^ 2)⁻¹)) := by sorry
