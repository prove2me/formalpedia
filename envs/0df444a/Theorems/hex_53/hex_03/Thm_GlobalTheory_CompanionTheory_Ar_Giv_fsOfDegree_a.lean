-- Prove2me | Theorems.hex_53.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Giv_fsOfDegree_a
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.fsOfDegree_a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:34:00.949489+00:00
-- url     : https://prove2.me/theorems/53033602-ea88-5de6-892f-2bfee4103684
-- title:
--   Giv: fs Of Degree a
-- statement:
--   The Giv construction uses the fs Of Degree a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PieceDegreeOfIntersectionAndResolution.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PieceDegreeOfIntersectionAndResolution.lean#L27-L28

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_86.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralUniqueEmbeddingStatement
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstantStatement
import Definitions.hex_f0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetricStatement
import Definitions.hex_de.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumOverEmbeddingsUnitInvarianceStatement
import Definitions.hex_57.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsConjInvariant
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PieceDegreeOfIntersectionAndResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.fsOfDegree_a {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (A : HermLine ι) :
    (fsOfDegree A).a = A.a := by sorry
