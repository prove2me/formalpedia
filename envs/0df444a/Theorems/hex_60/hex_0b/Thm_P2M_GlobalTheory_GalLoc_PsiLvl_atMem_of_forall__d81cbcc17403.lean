-- Prove2me | Theorems.hex_60.hex_0b.Thm_P2M_GlobalTheory_GalLoc_PsiLvl_atMem_of_forall__d81cbcc17403
-- name    : P2M_GlobalTheory_GalLoc_PsiLvl_atMem_of_forall__d81cbcc17403
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:58:25.959653+00:00
-- url     : https://prove2.me/theorems/600b71ee-6603-521a-9883-06973a90ee4e
-- title:
--   P2 M Global Theory Gal Loc Psi Lvl at Mem of forall  d81cbcc17403: P2 M Global Theory Gal Loc Psi Lvl at Mem of forall  d81cbcc17403
-- statement:
--   The P2 M Global Theory Gal Loc Psi Lvl at Mem of forall  d81cbcc17403 construction uses the P2 M Global Theory Gal Loc Psi Lvl at Mem of forall  d81cbcc17403 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PsiReadWithLoc.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PsiReadWithLoc.lean#L20-L25

import Definitions.hex_d3.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterOfLocalLanglands
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_bf.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ThetaDataExists
import Definitions.hex_c9.hex_4e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceOfExtension
import Definitions.hex_88.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RootsOfUnityRingLeWittIntegers
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_cb.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PsiReadWithLoc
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
noncomputable section
open GlobalTheory GlobalTheory.GalLoc GlobalTheory.GalLoc.PsiLvl

theorem P2M_GlobalTheory_GalLoc_PsiLvl_atMem_of_forall__d81cbcc17403 {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {p : _root_.GlobalTheory.HeightCounting.Up.LayPAlt hL}
    (h : ∀ K B f T w Z Wt p0 t nch n c, p K B f T w Z Wt p0 t nch n c) : _root_.GlobalTheory.HeightCounting.Up.MemberAtLayerPoint hL p := by sorry

alias «GlobalTheory».«GalLoc».«PsiLvl».«atMem_of_forall'» := P2M_GlobalTheory_GalLoc_PsiLvl_atMem_of_forall__d81cbcc17403
