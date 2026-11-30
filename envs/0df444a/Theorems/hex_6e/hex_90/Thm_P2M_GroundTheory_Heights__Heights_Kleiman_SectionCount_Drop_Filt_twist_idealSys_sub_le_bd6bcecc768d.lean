-- Prove2me | Theorems.hex_6e.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_twist_idealSys_sub_le_bd6bcecc768d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_twist_idealSys_sub_le_bd6bcecc768d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:04.705478+00:00
-- url     : https://prove2.me/theorems/6e904347-41c4-402c-908e-b82183e2091b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt twist ideal Sys sub le bd6bcecc768d: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt twist ideal Sys sub le bd6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt twist ideal Sys sub le bd6bcecc768d construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt twist ideal Sys sub le bd6bcecc768d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L88-L93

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
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_twist_idealSys_sub_le_bd6bcecc768d (F : SubSystem S x Ω) (J : Ideal (Poly S N)) (I : Chart x) :
    (F.twist (idealSys x J)).sub I ≤ F.sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«twist_idealSys_sub_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_twist_idealSys_sub_le_bd6bcecc768d
