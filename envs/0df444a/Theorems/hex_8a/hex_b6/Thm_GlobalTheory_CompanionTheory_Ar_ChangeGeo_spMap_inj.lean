-- Prove2me | Theorems.hex_8a.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_ChangeGeo_spMap_inj
-- name    : GlobalTheory.CompanionTheory.Ar.ChangeGeo.spMap_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:32:54.872425+00:00
-- url     : https://prove2.me/theorems/8ab67cbb-0fb5-5236-b099-0ef0de11e169
-- title:
--   Change Geo: sp Map inj
-- statement:
--   The Change Geo construction uses the sp Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGoodPrimesFinite.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGoodPrimesFinite.lean#L33-L36

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_1f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModelStatement
import Definitions.hex_b7.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBasesStatement
import Definitions.hex_f6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPointStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_d8.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteExtensionPrimesStatement
import Definitions.hex_c4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAfterFiniteExtensionStatement
import Definitions.hex_39.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsCompatibleAlongMapStatement
import Definitions.hex_3d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompComparisonLeftStatement
import Definitions.hex_ad.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompComparisonMiddleStatement
import Definitions.hex_08.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompComparisonRightStatement
import Definitions.hex_3e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGoodPrimesFinite
import Theorems.hex_f7.hex_bd.Thm_GlobalTheory_FamRep_spMap_inj
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_47.hex_66.Thm_GlobalTheory_KS_KerZero_spMap_inj
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_6c.hex_5f.Thm_GlobalTheory_Reg_CellChart_spMap_inj
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_ZM_CoordChart_spMap_inj
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZM_DenseFib_spMap_inj
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_inj
import Theorems.hex_fa.hex_87.Thm_PositivityTheory_HtPt_Ml_spMap_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChangeGeo

theorem GlobalTheory.CompanionTheory.Ar.ChangeGeo.spMap_inj {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : spMap a = spMap b) : a = b := by sorry
