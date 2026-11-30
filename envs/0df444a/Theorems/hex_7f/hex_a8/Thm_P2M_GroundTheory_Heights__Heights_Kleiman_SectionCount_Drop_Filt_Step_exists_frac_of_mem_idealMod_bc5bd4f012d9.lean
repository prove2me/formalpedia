-- Prove2me | Theorems.hex_7f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:37.051651+00:00
-- url     : https://prove2.me/theorems/7fa88a18-eba6-402e-9456-1543a58dea80
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step exists frac of mem ideal Mod bc5bd4f012d9: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step exists frac
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step exists frac of mem ideal Mod bc5bd4f012d9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step exists frac of mem ideal Mod bc5bd4f012d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L19-L36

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9 {J : Ideal (Poly S N)} {I : Chart x} {z : Ω}
    (hz : z ∈ idealMod J I) : ∃ (h t : Poly S N) (d : ℕ), h ∈ J ∧ t ∈ monos I.1 ∧
      h.IsHomogeneous d ∧ t.IsHomogeneous d ∧ z = aeval x h / aeval x t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«exists_frac_of_mem_idealMod» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9
