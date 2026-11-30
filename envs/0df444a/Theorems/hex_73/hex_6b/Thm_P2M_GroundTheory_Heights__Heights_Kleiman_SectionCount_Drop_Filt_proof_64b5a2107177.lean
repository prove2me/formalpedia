-- Prove2me | Theorems.hex_73.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_proof_64b5a2107177
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_proof_64b5a2107177
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:21:45.564884+00:00
-- url     : https://prove2.me/theorems/736b5730-4328-44cf-b92e-f87a294256eb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt proof 64b5a2107177: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt proof 64b5a2107177
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt proof 64b5a2107177 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt proof 64b5a2107177 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L169-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L169-L459

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
import Theorems.hex_07.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Exists_proof_9fa489fa0269
import Theorems.hex_c7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubvarDrop_proof_4b488f96c14b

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
open SectionCount.Drop.Filt

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_proof_64b5a2107177 (hK : SectionCount.Drop.Filt.Kernel.Statement.{u, w})
    (hS : SectionCount.Drop.Filt.Step.Statement.{u, w})
    (hF : SectionCount.Drop.Filt.Finite.Statement.{u, w}) :
    SectionCount.Drop.Filt.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_proof_64b5a2107177
