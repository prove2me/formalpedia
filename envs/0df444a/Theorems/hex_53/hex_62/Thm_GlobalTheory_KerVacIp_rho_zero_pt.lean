-- Prove2me | Theorems.hex_53.hex_62.Thm_GlobalTheory_KerVacIp_rho_zero_pt
-- name    : GlobalTheory.KerVacIp.rho_zero_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:33.818631+00:00
-- url     : https://prove2.me/theorems/5362047f-4d39-5171-9dd0-bc94b7929f26
-- title:
--   Ker Vac Ip: rho zero pt
-- statement:
--   The Ker Vac Ip construction uses the rho zero pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsVacuaInnerEqConstMulTestInner.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsVacuaInnerEqConstMulTestInner.lean#L46-L49

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
import Definitions.hex_8a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KZeroOnFrConstEntire
import Definitions.hex_30.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpace
import Definitions.hex_7d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InnerProductTranslatedVacuaEqGaussianKernelStatement
import Definitions.hex_e1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsVacuaInnerEqConstMulTestInner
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
open GlobalTheory GlobalTheory.KerVacIp
variable {D : D7} {S T : HSp D} (C : Ctx S T)

theorem GlobalTheory.KerVacIp.rho_zero_pt (f : WO S T → ℂ) : C.rho 0 f = f := by sorry
