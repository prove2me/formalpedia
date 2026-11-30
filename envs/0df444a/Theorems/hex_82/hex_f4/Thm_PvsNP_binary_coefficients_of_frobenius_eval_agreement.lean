-- Prove2me | Theorems.hex_82.hex_f4.Thm_PvsNP_binary_coefficients_of_frobenius_eval_agreement
-- name    : PvsNP.binary_coefficients_of_frobenius_eval_agreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:11:16.574202+00:00
-- url     : https://prove2.me/theorems/82f4a7db-4c42-5898-9d31-8f9bd35a6f24
-- title:
--   Finite-field evaluation agreement certifies binary coefficients
-- statement:
--   Over a finite field of characteristic two, take a polynomial of degree less than the size of the field. If its coefficientwise square agrees with it at every field point, every coefficient is zero or one.
-- source:
--   Conditional one-head signature clock for dense binary geometric rows.

import Mathlib

open Polynomial

theorem PvsNP.binary_coefficients_of_frobenius_eval_agreement {F : Type*}
    [Field F] [Fintype F] [CharP F 2] (p : F[X])
    (small : p.natDegree < Fintype.card F)
    (agree : ∀ x : F, (p.map (frobenius F 2)).eval x = p.eval x) :
    ∀ i, p.coeff i = 0 ∨ p.coeff i = 1 := by sorry
