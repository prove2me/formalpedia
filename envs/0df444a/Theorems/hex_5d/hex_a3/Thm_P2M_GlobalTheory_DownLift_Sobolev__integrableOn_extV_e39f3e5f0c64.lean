-- Prove2me | Theorems.hex_5d.hex_a3.Thm_P2M_GlobalTheory_DownLift_Sobolev__integrableOn_extV_e39f3e5f0c64
-- name    : P2M_GlobalTheory_DownLift_Sobolev__integrableOn_extV_e39f3e5f0c64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:31.773431+00:00
-- url     : https://prove2.me/theorems/5da34dfb-d72e-5d7c-b432-830e5e371364
-- title:
--   P2 M Global Theory Down Lift Sobolev  integrable On ext V e39f3e5f0c64: P2 M Global Theory Down Lift Sobolev  integrable On ext V e39f3e5f0c64
-- statement:
--   The P2 M Global Theory Down Lift Sobolev  integrable On ext V e39f3e5f0c64 construction uses the P2 M Global Theory Down Lift Sobolev  integrable On ext V e39f3e5f0c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DownwardThetaIntegralSobolevContinuous.lean#L35-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DownwardThetaIntegralSobolevContinuous.lean#L35-L60

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelIteratedIntegralsSwap
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_78.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaIntegralSobolevContinuous
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.Sobolev₂
open GlobalTheory.Size GlobalTheory.Grow
open scoped ComplexOrder
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_DownLift_Sobolev__integrableOn_extV_e39f3e5f0c64 (R : RealDat D A Ks) (hm : R.IsModels) (i : Fin D.R.m) (t : T) (y : (R.HV i t).H)
    (l : (R.cV i).W →ₗ[ℂ] ℂ) : IntegrableOn (fun h => l (R.extV i t y h)) (R.fdV i t) (R.νV i t) := by sorry

alias «GlobalTheory».«DownLift».«Sobolev₂».«integrableOn_extV» := P2M_GlobalTheory_DownLift_Sobolev__integrableOn_extV_e39f3e5f0c64
