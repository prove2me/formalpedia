-- Prove2me | Theorems.hex_6d.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TopNine_nineGeoU_of_given
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TopNine.nineGeoU_of_given
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:19.990317+00:00
-- url     : https://prove2.me/theorems/6d7d786a-38f4-5f9e-a4ef-0033e6e83a93
-- title:
--   Top Nine: nine Geo U of given
-- statement:
--   The Top Nine construction uses the nine Geo U of given property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGeometricHeightConstants.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGeometricHeightConstants.lean#L17-L25

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_af.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspHeightUpperStatement
import Definitions.hex_f8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSumStatement
import Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDegreeLowerStatement
import Definitions.hex_fb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGeometricHeightConstants
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TopNine

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TopNine.nineGeoU_of_given (hG : Top.Given) (hW : Out.WeilSt) (hF : Fl.FlatDegree) :
    ∃ Ch Cu : ℝ, NineGeoU Ch Cu := by sorry
