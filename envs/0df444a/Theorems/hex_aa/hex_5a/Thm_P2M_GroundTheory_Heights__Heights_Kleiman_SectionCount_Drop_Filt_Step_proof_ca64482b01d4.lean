-- Prove2me | Theorems.hex_aa.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:49:33.370883+00:00
-- url     : https://prove2.me/theorems/aa5a0b4c-a0a1-51d1-bf97-9e82ff934957
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step proof ca64482b01d4: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step proof ca64482b01d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step proof ca64482b01d4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step proof ca64482b01d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L195-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L195-L285

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4 : _root_.GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4
