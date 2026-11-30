-- Prove2me | Theorems.hex_d6.hex_d2.Thm_GlobalTheory_idem_retract_coords
-- name    : GlobalTheory.idem_retract_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:34.066424+00:00
-- url     : https://prove2.me/theorems/d6d2aaab-6ba9-47b7-81bf-b4d433af6e95
-- title:
--   Global Theory: idem retract coords
-- statement:
--   The Global Theory construction uses the idem retract coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsRangeIdempotentOfRetract.lean#L6-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsRangeIdempotentOfRetract.lean#L6-L79

import Mathlib
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GlobalTheory

theorem GlobalTheory.idem_retract_coords : ∀ {C : Type} [CommRing C] [IsLocalRing C] (I : Ideal C), I ≠ ⊤ →
  ∀ {W : Type u} [AddCommGroup W] [Module C W] (m : ℕ) (s : W →ₗ[C] (Fin m → C ⧸ I))
  (r : (Fin m → C ⧸ I) →ₗ[C] W), r ∘ₗ s = LinearMap.id →
  ∀ (p : Module.End C W), p * p = p →
  ∃ (n : ℕ) (b : Fin n → W) (f : Fin n → W →ₗ[C] C ⧸ I),
    (∀ k, b k ∈ LinearMap.range p) ∧ (∀ k w, f k (p w) = f k w) ∧
    (∀ j k, f j (b k) = if j = k then 1 else 0) ∧
    (∀ w ∈ LinearMap.range p, (∀ k, f k w = 0) → w = 0) := by sorry
