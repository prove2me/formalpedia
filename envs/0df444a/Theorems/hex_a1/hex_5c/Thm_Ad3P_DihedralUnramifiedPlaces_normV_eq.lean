-- Prove2me | Theorems.hex_a1.hex_5c.Thm_Ad3P_DihedralUnramifiedPlaces_normV_eq
-- name    : Ad3P.DihedralUnramifiedPlaces.normV_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T19:30:07.02228+00:00
-- url     : https://prove2.me/theorems/a15cf3a0-bd71-566a-8357-ea7e84c98dc5
-- title:
--   Dihedral Unramified Places: norm V eq
-- statement:
--   The Dihedral Unramified Places construction uses the norm V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/ToIdeleSq.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/ToIdeleSq.lean#L50-L51

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_6e.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_ToIdeleSq
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_9e.hex_87.Thm_UpperTheory_V_Sd_EG_normV_eq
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

theorem Ad3P.DihedralUnramifiedPlaces.normV_eq (v : Ad3.Pl) : Formalism.ConjugateSelfDual.normV v = Ad3.pOf v := by sorry
