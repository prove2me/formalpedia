-- Prove2me | Theorems.hex_c5.hex_82.Thm_GlobalTheory_Ker_RealScalar_actO_finW
-- name    : GlobalTheory.Ker.RealScalar.actO_finW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:28:54.31377+00:00
-- url     : https://prove2.me/theorems/c582f674-05de-56dc-9afd-e44a917abedb
-- title:
--   Real Scalar: act O fin W
-- statement:
--   The Real Scalar construction uses the act O fin W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionTranslatesThetaByUnitScalar.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionTranslatesThetaByUnitScalar.lean#L73-L76

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_a6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchurHeisG
import Definitions.hex_8a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KZeroOnFrConstEntire
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_94.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasicStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunctionStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_7d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InnerProductTranslatedVacuaEqGaussianKernelStatement
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionTranslatesThetaByUnitScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.RealScalar
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.Ker.RealScalar.actO_finW {h : GA D S} (hh : h ∈ GinfC S) {g : GA D T} (hg : g ∈ GinfC T)
    (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) : actO S T h g (finW S T y) = finW S T y := by sorry
