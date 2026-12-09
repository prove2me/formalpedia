-- Prove2me | Theorems.hex_98.hex_8a.Thm_HKOT23_FiniteSampler_two_level_givens_action
-- name    : HKOT23.FiniteSampler.two_level_givens_action
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:27:15.909558+00:00
-- url     : https://prove2.me/theorems/988a21b3-b271-5280-9481-bbcdac5567f2
-- title:
--   Two-coordinate Givens action on a larger register
-- statement:
--   An embedded special unitary can eliminate the second amplitude in a chosen pair while preserving every other amplitude. The first amplitude becomes the nonnegative norm of the pair.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open Matrix
open Matrix Complex
open scoped ComplexConjugate

open Classical in
theorem HKOT23.FiniteSampler.two_level_givens_action (n : ℕ) (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (v : Fin (2+n) → ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      let a := v (e (Sum.inl 0))
      let b := v (e (Sum.inl 1))
      let W := Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1)
      W ∈ Matrix.specialUnitaryGroup (Fin (2+n)) ℂ ∧
        (W *ᵥ v) (e (Sum.inl 0)) = (Real.sqrt (Complex.normSq a+Complex.normSq b) : ℂ) ∧
        (W *ᵥ v) (e (Sum.inl 1)) = 0 ∧
        ∀ j, (W *ᵥ v) (e (Sum.inr j)) = v (e (Sum.inr j)) := by sorry
