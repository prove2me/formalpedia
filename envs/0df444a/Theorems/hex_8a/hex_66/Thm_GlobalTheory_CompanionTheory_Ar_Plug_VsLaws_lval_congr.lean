-- Prove2me | Theorems.hex_8a.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Plug_VsLaws_lval_congr
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.VsLaws.lval_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:51.608618+00:00
-- url     : https://prove2.me/theorems/8a66b70b-c796-554b-8ac1-08aac7bda260
-- title:
--   Vs Laws: lval congr
-- statement:
--   The Vs Laws construction uses the lval congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodDatumParameters.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodDatumParameters.lean#L72-L82

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_1d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntAll
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntFrExtOfGoodLevel
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_c4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliExistsNumberFieldPointStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspOnRestrict
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_ec.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CardLower
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodDatumParameters
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open GlobalTheory.CompanionTheory.Ar.Plug.VsLaws

theorem GlobalTheory.CompanionTheory.Ar.Plug.VsLaws.lval_congr {n m : ℕ} (h : n = m) (hn : Fact n.Prime) (hm : Fact m.Prime) (zn : NeZero n) (zm : NeZero m) :
    (deriv (DirichletCharacter.LFunction
        (((quadraticChar (ZMod n)).ringHomComp (Int.castRingHom ℂ)) : DirichletCharacter ℂ n)) 1 /
      DirichletCharacter.LFunction
        (((quadraticChar (ZMod n)).ringHomComp (Int.castRingHom ℂ)) : DirichletCharacter ℂ n) 1).re =
    (deriv (DirichletCharacter.LFunction
        (((quadraticChar (ZMod m)).ringHomComp (Int.castRingHom ℂ)) : DirichletCharacter ℂ m)) 1 /
      DirichletCharacter.LFunction
        (((quadraticChar (ZMod m)).ringHomComp (Int.castRingHom ℂ)) : DirichletCharacter ℂ m) 1).re := by sorry
