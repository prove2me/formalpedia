-- Prove2me | Theorems.hex_bd.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_exists_form_of_mem_chartRingZ_bd5704c6aca4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_exists_form_of_mem_chartRingZ_bd5704c6aca4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:38.702842+00:00
-- url     : https://prove2.me/theorems/bd514895-9c16-5aa8-a9d1-bec00774fdd1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep exists form of mem chart Ring Z bd5704c6aca4: P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep exists form of mem chart Ring Z
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep exists form of mem chart Ring Z bd5704c6aca4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep exists form of mem chart Ring Z bd5704c6aca4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L81-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L81-L108

import Mathlib
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LocalRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_exists_form_of_mem_chartRingZ_bd5704c6aca4 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {x : Ω} (hx : x ∈ chartRingZ y c) :
    ∃ (N : K → ℕ) (H : MRing ι), IsMultiHomog H N ∧ aeval y H = x * ∏ k, y ⟨k, c k⟩ ^ N k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocalRep».«exists_form_of_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_exists_form_of_mem_chartRingZ_bd5704c6aca4
