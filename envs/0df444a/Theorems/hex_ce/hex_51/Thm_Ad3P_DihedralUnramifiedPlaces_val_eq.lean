-- Prove2me | Theorems.hex_ce.hex_51.Thm_Ad3P_DihedralUnramifiedPlaces_val_eq
-- name    : Ad3P.DihedralUnramifiedPlaces.val_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T19:26:21.610875+00:00
-- url     : https://prove2.me/theorems/ce51b009-23a0-5103-9866-3deb39917a6c
-- title:
--   Dihedral Unramified Places: val eq
-- statement:
--   The Dihedral Unramified Places construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/ToIdeleSq.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/ToIdeleSq.lean#L35-L48

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_6e.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_ToIdeleSq
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_e5.hex_a9.Thm_GlobalTheory_CharValCompare_Gen_val_eq
import Theorems.hex_bb.hex_39.Thm_GlobalTheory_ChooseForms_val_eq
import Theorems.hex_60.hex_11.Thm_GlobalTheory_FlagTan_IsDef_val_eq
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_LFun_IsEta_val_eq
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_2f.hex_e5.Thm_P2M_Formalism_BasicNotions_Examples__Tame_val_eq_210212283d05
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)
open Ad3P Ad3P.DihedralUnramifiedPlaces

theorem Ad3P.DihedralUnramifiedPlaces.val_eq {η : HeckeCharacter ℚ} {v : Ad3.Pl} (h : IsUnramifiedChar (localChar η v)) :
    (toH η).val v = localChar η v (unifUnit (Ad3.Qv v)) := by sorry
