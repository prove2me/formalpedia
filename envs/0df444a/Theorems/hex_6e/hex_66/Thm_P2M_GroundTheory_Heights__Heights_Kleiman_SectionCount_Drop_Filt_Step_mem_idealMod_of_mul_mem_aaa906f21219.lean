-- Prove2me | Theorems.hex_6e.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:14.359568+00:00
-- url     : https://prove2.me/theorems/6e660bc9-0d0f-5224-841e-06a7f37f20b8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem ideal Mod of mul mem aaa906f21219: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem ideal Mod o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem ideal Mod of mul mem aaa906f21219 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem ideal Mod of mul mem aaa906f21219 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L70-L94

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219 {J₁ pp : Ideal (Poly S N)} (hJ : primeOf (S := S) x ≤ J₁)
    {g : Poly S N} {e : ℕ} (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e)
    {I : Chart x} {i : Fin (N + 1)} (hi : i ∈ I.1) (a : chartRing S x I)
    (ha : (a : Ω) * (aeval x g / x i ^ e) ∈ idealMod J₁ I) : (a : Ω) ∈ idealMod pp I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«mem_idealMod_of_mul_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219
