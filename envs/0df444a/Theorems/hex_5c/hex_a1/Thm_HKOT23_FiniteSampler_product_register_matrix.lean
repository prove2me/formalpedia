-- Prove2me | Theorems.hex_5c.hex_a1.Thm_HKOT23_FiniteSampler_product_register_matrix
-- name    : HKOT23.FiniteSampler.product_register_matrix
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:21:37.78696+00:00
-- url     : https://prove2.me/theorems/5ca16654-52fe-5841-8d19-0750418d58d4
-- title:
--   Matrix product on independent registers
-- statement:
--   The product of entries for independent registers defines a monoid homomorphism, so chronological products tensorize.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem HKOT23.FiniteSampler.product_register_matrix {J : Type*} [Fintype J] [DecidableEq J] (X : J → Type*) [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] :
    ∃ T : (∀ j, Matrix (X j) (X j) ℂ) →*
         Matrix (∀ j, X j) (∀ j, X j) ℂ,
      ∀ A x y, T A x y = ∏ j, A j (x j) (y j) := by sorry
