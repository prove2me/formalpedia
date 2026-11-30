-- Prove2me | Theorems.hex_95.hex_6d.Thm_PvsNP_PolynomialSeedFibers_card_projected_polynomial_evaluations
-- name    : PvsNP.PolynomialSeedFibers.card_projected_polynomial_evaluations
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T14:22:29.998533+00:00
-- url     : https://prove2.me/theorems/956de558-554a-47ec-b452-ccadab4c742d
-- title:
--   Counting projected polynomial evaluations at distinct field points
-- statement:
--   Let F be a finite field and let a fixed coordinate equivalence represent its elements as a retained digit vector of length a and a discarded digit vector of length b over a finite alphabet B. Fix t distinct points in F and a retained digit vector for each point. Exactly |B|^(b t) times |F|^r arrays of t+r coefficients have those prescribed retained digits at the points, when evaluated as polynomials in ascending coefficient order.
-- source:
--   Lagrange interpolation and exact finite counting for polynomially generated address schedules.

import Mathlib

open scoped BigOperators

theorem PvsNP.PolynomialSeedFibers.card_projected_polynomial_evaluations
    {F B : Type} [Field F] [Fintype F] [Fintype B] {t r a b : ℕ}
    (nodes : Fin t → F) (distinct : Function.Injective nodes)
    (coordinates : F ≃ (Fin a → B) × (Fin b → B)) (values : Fin t → Fin a → B) :
    Nat.card {p : Fin (t+r) → F //
      (fun i => (coordinates (∑ j, p j * nodes i ^ (j : ℕ))).1) = values} =
      Fintype.card B ^ (b*t) * Fintype.card F ^ r := by sorry
