-- Prove2me | Theorems.hex_a8.hex_fb.Thm_PvsNP_product_of_clause_failure_counts_vanishes_iff_satisfiable
-- name    : PvsNP.product_of_clause_failure_counts_vanishes_iff_satisfiable
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:15.673912+00:00
-- url     : https://prove2.me/theorems/a8fb0a65-48e0-54f0-b56a-f2d478da8b19
-- title:
--   A scalar product of clause-failure counts detects satisfiability
-- statement:
--   For finitely many assignments and m Boolean clauses, choose a prime p greater than m. Multiply, in the field with p elements, the number of failed clauses for each assignment. This product is zero exactly when some assignment satisfies every clause.
-- source:
--   Finite-field product reduction from satisfiability using exact counts below the characteristic.

import Mathlib

theorem PvsNP.product_of_clause_failure_counts_vanishes_iff_satisfiable {Assignment : Type} [Fintype Assignment] {m : ℕ}
    (p : ℕ) [Fact p.Prime] (large : m < p)
    (clauses : Fin m → Assignment → Bool) :
    (Finset.univ.prod fun a : Assignment =>
      ((Finset.univ.filter fun j : Fin m => clauses j a = false).card : ZMod p)) = 0 ↔
      ∃ a : Assignment, ∀ j, clauses j a = true := by sorry
