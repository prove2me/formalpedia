-- Prove2me | Theorems.hex_92.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:43:00.747808+00:00
-- url     : https://prove2.me/theorems/92a13f06-f525-4754-a57e-452fcdd3588b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of block zero e9c3ec5057a1: P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of block zero e9c3ec5057a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of block zero e9c3ec5057a1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of block zero e9c3ec5057a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L13-L34

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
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
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1 {m : K → ℕ} (hm : ∀ k, 1 ≤ m k) {f : MvPolynomial (Σ k, ι k) ℂ}
    (hf : IsWeightedHomogeneous (blockWeight ι) f m) {x : (Σ k, ι k) → ℂ} {k : K}
    (hx : ∀ i, x ⟨k, i⟩ = 0) : eval x f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«eval_eq_zero_of_block_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1
