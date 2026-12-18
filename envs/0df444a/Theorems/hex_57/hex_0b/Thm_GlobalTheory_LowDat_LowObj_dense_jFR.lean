-- Prove2me | Theorems.hex_57.hex_0b.Thm_GlobalTheory_LowDat_LowObj_dense_jFR
-- name    : GlobalTheory.LowDat.LowObj.dense_jFR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:59:47.864392+00:00
-- url     : https://prove2.me/theorems/570bcbca-d413-5033-b980-ad77c1644182
-- title:
--   Low Obj: dense j FR
-- statement:
--   The Low Obj construction uses the dense j FR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerObjectAbelianPartTateIsometry.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerObjectAbelianPartTateIsometry.lean#L84-L87

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqNsmul
import Definitions.hex_8c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RankMulFinrank
import Definitions.hex_c6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionExtendsAbLocus
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmBaseOfCompleteDvr
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_08.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsCompatOfTateIsometriesStatement
import Definitions.hex_64.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGradedTateIsoLowerDatumStatement
import Definitions.hex_19.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoSpreadGenericNoetherianDomainStatement
import Definitions.hex_82.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerObjectAbelianPartTateIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.LowObj
variable (R : Type) [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.LowDat.LowObj.dense_jFR : DenseRange (jFK (R := R) F ≫ jK R :) := by sorry
