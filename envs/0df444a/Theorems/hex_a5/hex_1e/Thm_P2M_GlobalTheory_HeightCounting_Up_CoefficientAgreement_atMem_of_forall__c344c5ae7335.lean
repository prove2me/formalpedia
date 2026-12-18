-- Prove2me | Theorems.hex_a5.hex_1e.Thm_P2M_GlobalTheory_HeightCounting_Up_CoefficientAgreement_atMem_of_forall__c344c5ae7335
-- name    : P2M_GlobalTheory_HeightCounting_Up_CoefficientAgreement_atMem_of_forall__c344c5ae7335
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:38:03.762962+00:00
-- url     : https://prove2.me/theorems/a51ec3a0-544c-5ff9-a943-fd162d04a56b
-- title:
--   P2 M Global Theory Height Counting Up Coefficient Agreement at Mem of forall  c344c5ae7335: P2 M Global Theory Height Counting Up Coefficient Agreement at Mem of forall  c344c5ae7335
-- statement:
--   The P2 M Global Theory Height Counting Up Coefficient Agreement at Mem of forall  c344c5ae7335 construction uses the P2 M Global Theory Height Counting Up Coefficient Agreement at Mem of forall  c344c5ae7335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AtMemOfForall.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AtMemOfForall.lean#L15-L20

import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientFieldEqLevel
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_bf.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ThetaDataExists
import Definitions.hex_c9.hex_4e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceOfExtension
import Definitions.hex_88.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RootsOfUnityRingLeWittIntegers
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_0f.hex_08.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AtMemOfForall
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.HeightCounting.Up.RealOfReading
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.CoefficientAgreement

theorem P2M_GlobalTheory_HeightCounting_Up_CoefficientAgreement_atMem_of_forall__c344c5ae7335 {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {p : _root_.GlobalTheory.HeightCounting.Up.LayPAlt hL}
    (h : ∀ K B f T w Z Wt p0 t nch n c, p K B f T w Z Wt p0 t nch n c) : _root_.GlobalTheory.HeightCounting.Up.MemberAtLayerPoint hL p := by sorry

alias «GlobalTheory».«HeightCounting».«Up».«CoefficientAgreement».«atMem_of_forall'» := P2M_GlobalTheory_HeightCounting_Up_CoefficientAgreement_atMem_of_forall__c344c5ae7335
