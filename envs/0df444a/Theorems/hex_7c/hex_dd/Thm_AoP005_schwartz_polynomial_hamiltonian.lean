-- Prove2me | Theorems.hex_7c.hex_dd.Thm_AoP005_schwartz_polynomial_hamiltonian
-- name    : AoP005.schwartz_polynomial_hamiltonian
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:25:40.00446+00:00
-- url     : https://prove2.me/theorems/7cdd63d4-ca6a-596c-b282-90025da3af98
-- title:
--   Goal — polynomial position/momentum Hamiltonians preserve Schwartz
-- statement:
--   AoP #005 question 3 (concrete form): a Hamiltonian that is a polynomial of position and momentum maps Schwartz functions to Schwartz functions. Stated via the two building blocks (polynomial multiplication and differentiation), which generate all polynomial position/momentum operators. A known result (Textbook).
-- source:
--   https://assumptionsofphysics.org/problems/005-BetterQuantumStateSpace

import Mathlib

namespace AoP005
theorem schwartz_polynomial_hamiltonian :
    (∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ),
      ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = (p.eval x : ℂ) * f x) ∧
    (∀ (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (v : EuclideanSpace ℝ (Fin n)),
      ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = fderiv ℝ (⇑f) x v) := by sorry
end AoP005
