-- Prove2me | Theorems.hex_d6.hex_cd.Thm_PvsNP_uniform_linear_countdown_requires_full_width
-- name    : PvsNP.uniform_linear_countdown_requires_full_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:24.304718+00:00
-- url     : https://prove2.me/theorems/d6cd00dd-8093-5fba-bfc6-227afaef7675
-- title:
--   A common linear countdown model needs one dimension per possible start
-- statement:
--   Take the integers from zero through n−1, with the transition that subtracts one and leaves zero fixed. Suppose a common encoding maps these states into a finite-dimensional vector space over a field. One linear map implements the transition on encoded states and a linear functional returns one exactly at zero and zero elsewhere. Then the vector space has dimension at least n. For a b-bit register this gives 2^b dimensions.
-- source:
--   Exact evaluation of compressed dependency trees with linear contexts, section A binary countdown needs full uniform linear width, recorded-diagonal-linear-tree-contexts.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.uniform_linear_countdown_requires_full_width {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (n : ℕ) (encode : ℕ → V)
    (advance : V →ₗ[K] V) (observe : V →ₗ[K] K)
    (stepExact : ∀ x < n, advance (encode x) = encode (x - 1))
    (zeroExact : ∀ x < n, observe (encode x) = if x = 0 then 1 else 0) :
    n ≤ Module.finrank K V := by sorry
