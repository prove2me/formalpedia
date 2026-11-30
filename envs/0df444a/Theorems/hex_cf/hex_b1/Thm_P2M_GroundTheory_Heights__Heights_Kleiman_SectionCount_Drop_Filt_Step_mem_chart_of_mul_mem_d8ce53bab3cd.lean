-- Prove2me | Theorems.hex_cf.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:16:58.778049+00:00
-- url     : https://prove2.me/theorems/cfb15725-b680-56f9-bf0f-a057a7ef0749
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem chart of mul mem d8ce53bab3cd: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem chart of mul me
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem chart of mul mem d8ce53bab3cd construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mem chart of mul mem d8ce53bab3cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L144-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L144-L176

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd {J₁ pp : Ideal (Poly S N)} (hJ : primeOf (S := S) x ≤ J₁)
    {g : Poly S N} {e : ℕ} (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e)
    (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) (Qi Q' : Submodule (chartRing S x I) Ω)
    (hQ : Qi * Q' = 1) {y : Ω} (hy : y ∈ twistMod S x (-(e : ℤ)) I * Qi)
    (hgy : aeval x g * y ∈ idealMod J₁ I * Qi) :
    y ∈ idealMod pp I * (twistMod S x (-(e : ℤ)) I * Qi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«mem_chart_of_mul_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd
