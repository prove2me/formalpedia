-- Prove2me | Theorems.hex_84.hex_03.Thm_kaplansky9_u_invariant_reduction_flat
-- name    : kaplansky9_u_invariant_reduction_flat
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T14:06:40.742079+00:00
-- url     : https://prove2.me/theorems/8403bc2f-a3e6-542c-9768-5e879621b142
-- title:
--   Two-obstruction reduction for Kaplansky u-invariant 9 (Izhboldin)
-- statement:
--   Reduces the existence of a field of u-invariant 9 to a countable seed subfield and an affine quadric extension step avoiding 4-fold Pfister similarities and quaternion matrix models of the even Clifford algebra.

import Mathlib

theorem kaplansky9_u_invariant_reduction_flat
    (seed : ∃ (K : Subfield ℂ) (_ : Countable K) (a : Fin 9 → K),
        (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
          ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
            ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i, a i * x i ^ 2) ∧
        ∀ p q : K, p ≠ 0 → q ≠ 0 →
          IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
            Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
    (extend : let P (K : Subfield ℂ) (a : Fin 9 → K) : Prop :=
        (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
          ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
            ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i, a i * x i ^ 2) ∧
        ∀ p q : K, p ≠ 0 → q ≠ 0 →
          IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
            Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))
      ∀ (K : Subfield ℂ) [Countable K] (a : Fin 9 → K), P K a →
        ∀ b : Fin 9 → K, (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) = 0 → x = 0) →
          (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) ≠ 1) →
          ∃ (E : Subfield ℂ) (_ : Countable E) (h : K ≤ E),
            P E (Subfield.inclusion h ∘ a) ∧
            ∃ y : Fin 9 → E, (∑ i, Subfield.inclusion h (b i) * y i ^ 2) = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)),
      IsGreatest {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate} 9 := by sorry
