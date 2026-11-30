-- Prove2me | Theorems.hex_b8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Finite_proof_81525aef070a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Finite_proof_81525aef070a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:33:07.864646+00:00
-- url     : https://prove2.me/theorems/b8c63f89-4f60-4474-ae2f-20e1637d614d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Finite proof 81525aef070a: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Finite proof 81525aef070a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Finite proof 81525aef070a construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Finite proof 81525aef070a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltFinite.lean#L49-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltFinite.lean#L49-L94

import Mathlib
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_30.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechH0SectionsHypothesesLine
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_7b.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltFinite
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_d3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Restrict_proof_9254d696b6ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Finite_proof_81525aef070a
    (hRQ : PrimeFiltration.RestrictQuot.Statement.{u, w})
    (hH0 : CechZerothCohomologySections.Statement.{u, w, w})
    (hFS : FiniteSections.Statement.{u, w}) :
    SectionCount.Drop.Filt.Finite.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Finite».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Finite_proof_81525aef070a
