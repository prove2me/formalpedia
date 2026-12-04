-- Prove2me | Theorems.hex_8e.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Giv_embeddingPieces_of_resK
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.embeddingPieces_of_resK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:11:54.436279+00:00
-- url     : https://prove2.me/theorems/8e59a83b-be98-5cff-bb6d-d7577d5003fc
-- title:
--   Giv: embedding Pieces of res K
-- statement:
--   The Giv construction uses the embedding Pieces of res K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EmbeddingPiecesOfIntersectionAndResolution.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EmbeddingPiecesOfIntersectionAndResolution.lean#L21-L28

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
import Definitions.hex_29.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingPieces
import Definitions.hex_91.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPiecesAdditive
import Definitions.hex_e0.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PieceDegreeOfIntersectionAndResolutionStatement
import Definitions.hex_01.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatementStatement
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddingPiecesOfIntersectionAndResolution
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

theorem GlobalTheory.CompanionTheory.Ar.Giv.embeddingPieces_of_resK (hA : ArithIntersectionSystemStatement)
    (hR : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement) :
    GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingPieces.Statement := by sorry
