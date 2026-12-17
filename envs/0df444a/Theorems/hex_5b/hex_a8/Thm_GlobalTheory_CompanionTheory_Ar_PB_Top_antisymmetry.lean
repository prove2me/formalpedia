-- Prove2me | Theorems.hex_5b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Top_antisymmetry
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Top.antisymmetry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:45:42.273657+00:00
-- url     : https://prove2.me/theorems/5ba81a67-e38c-5272-b93a-39269e22e7b2
-- title:
--   Top: antisymmetry
-- statement:
--   The Top construction uses the antisymmetry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/Antisymmetry.lean#L19-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/Antisymmetry.lean#L19-L80

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_91.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdjacentSwapHeightPolynomialRelationStatement
import Definitions.hex_2d.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExistsStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_77.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightTransformInjectiveLinearStatement
import Definitions.hex_ca.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNextStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightForm
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EtaleLocalizationAtPrimeTensorOfEtaleAway
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_97.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_Antisymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Top

theorem GlobalTheory.CompanionTheory.Ar.PB.Top.antisymmetry : Antisymmetry := by sorry
