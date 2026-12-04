-- Prove2me | Theorems.hex_6a.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hodgeFlagArith
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.hodgeFlagArith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:02:04.410178+00:00
-- url     : https://prove2.me/theorems/6a67c256-6b23-568a-9ed1-19eaabbd4784
-- title:
--   Giv: hodge Flag Arith
-- statement:
--   The Giv construction uses the hodge Flag Arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PushDownOfArithIntersectionSystem.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PushDownOfArithIntersectionSystem.lean#L23-L25

import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_b7.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPushDown
import Definitions.hex_ef.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagArith
import Definitions.hex_8a.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagNeZero
import Definitions.hex_c2.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagRatioTrdeg
import Definitions.hex_96.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagRatioFieldEq
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Definitions.hex_27.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionFormulaOfArithSystem
import Definitions.hex_16.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeOfArithSystemStatement
import Definitions.hex_15.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PushDownOfArithIntersectionSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.LowerBoundFree

theorem GlobalTheory.CompanionTheory.Ar.Giv.hodgeFlagArith : HodgeFlagArith.Statement := by sorry
