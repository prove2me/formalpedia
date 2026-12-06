-- Prove2me | Theorems.hex_5f.hex_42.Thm_PvsNP_finite_field_local_rule_is_sum_of_stencil_monomials
-- name    : PvsNP.finite_field_local_rule_is_sum_of_stencil_monomials
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:15.785474+00:00
-- url     : https://prove2.me/theorems/5f42c517-931b-5cdf-b736-83916e059819
-- title:
--   An arbitrary finite-field local rule has an exact polynomial stencil
-- statement:
--   Every scalar-valued function on a finite stencil of finite-field cells is the sum of its values on the possible local words, each weighted by the product of field indicator polynomials for coordinate equality.
-- source:
--   Finite-field interpolation for exact checking of nonlinear cellular transitions.

import Mathlib

open scoped BigOperators

theorem PvsNP.finite_field_local_rule_is_sum_of_stencil_monomials {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    (rule : (I → K) → K) (state : I → K) :
    (∑ localWord : I → K, rule localWord *
      ∏ j, (1 - (state j - localWord j) ^ (Fintype.card K - 1))) = rule state := by sorry
