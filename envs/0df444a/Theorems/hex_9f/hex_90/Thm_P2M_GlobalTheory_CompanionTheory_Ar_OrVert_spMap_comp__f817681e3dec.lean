-- Prove2me | Theorems.hex_9f.hex_90.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OrVert_spMap_comp__f817681e3dec
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_OrVert_spMap_comp__f817681e3dec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:37:57.587369+00:00
-- url     : https://prove2.me/theorems/9f905b56-e7e7-57ef-8f8d-eef41aa58c28
-- title:
--   P2 M Global Theory Companion Theory Ar Or Vert sp Map comp  f817681e3dec: P2 M Global Theory Companion Theory Ar Or Vert sp Map comp  f817681e3dec
-- statement:
--   The P2 M Global Theory Companion Theory Ar Or Vert sp Map comp  f817681e3dec construction uses the P2 M Global Theory Companion Theory Ar Or Vert sp Map comp  f817681e3dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualMapComp.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualMapComp.lean#L122-L126

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_aa.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationRingCentreInChartStatement
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGenericStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_67.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeEigenProjectorExistsStatement
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCoefficientRatioIntegralStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_a6.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembershipStatement
import Definitions.hex_4a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimesStatement
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open Top HodgeCpt

theorem P2M_GlobalTheory_CompanionTheory_Ar_OrVert_spMap_comp__f817681e3dec {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spMap (b.comp a) = spMap b ≫ spMap a := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«OrVert».«spMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_OrVert_spMap_comp__f817681e3dec
