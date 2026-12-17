-- Prove2me | Theorems.hex_55.hex_93.Thm_P2M_GlobalTheory_JSW_WhitSmooth_hasFDerivAt_chart_whit__8795cc628037
-- name    : P2M_GlobalTheory_JSW_WhitSmooth_hasFDerivAt_chart_whit__8795cc628037
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:31.958354+00:00
-- url     : https://prove2.me/theorems/5593f47f-9d90-5f87-9309-c9ed77468c6f
-- title:
--   P2 M Global Theory JSW Whit Smooth has FDeriv At chart whit  8795cc628037: P2 M Global Theory JSW Whit Smooth has FDeriv At chart whit  8795cc628037
-- statement:
--   The P2 M Global Theory JSW Whit Smooth has FDeriv At chart whit  8795cc628037 construction uses the P2 M Global Theory JSW Whit Smooth has FDeriv At chart whit  8795cc628037 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartGlobalWhittakerCoefficient.lean#L79-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartGlobalWhittakerCoefficient.lean#L79-L98

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBumpShintani
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWhittakerBumpExtensionSchurComplementStatement
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalWhittakerCoefficientLinearArchimedeanKerne
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartGlobalWhittakerCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitSmooth
open GroundTheory.Automorphic.FourierWhittaker GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_JSW_WhitSmooth_hasFDerivAt_chart_whit__8795cc628037 {φ : Sm E a} (h : Good φ) (g : GA E a) :
    HasFDerivAt (chart (GlobalTheory.JSW.whit φ.1) g)
      (∑ i, GlobalTheory.JSW.whit (lie E a (Module.finBasis ℝ (Lie E a) i) φ).1 g • coef i (oneL E a)) (oneL E a) := by sorry

alias «GlobalTheory».«JSW».«WhitSmooth».«hasFDerivAt_chart_whit'» := P2M_GlobalTheory_JSW_WhitSmooth_hasFDerivAt_chart_whit__8795cc628037
