-- Prove2me | Theorems.hex_ca.hex_a1.Thm_QuadraticShiftSums_shifted_square_character_distribution
-- name    : QuadraticShiftSums.shifted_square_character_distribution
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T13:14:15.798473+00:00
-- url     : https://prove2.me/theorems/caa1bb57-60ec-5dcc-9ee0-bec94e84b32f
-- title:
--   Quadratic character distribution of a nonzero shift of a square
-- statement:
--   Let $K$ be a finite field of odd characteristic, let $\chi$ be its quadratic character, and let $d\in K^\times$. Write $C_j$ for the number of $x\in K$ with $\chi(x^2-d)=j$.
--
--   The signed sum is $-1$. The three counts satisfy
--   $$ C_0=1+\chi(d),\qquad 2C_1=|K|-C_0-1,\qquad 2C_{-1}=|K|-C_0+1. $$
-- source:
--   Lidl and Niederreiter, Finite Fields, second edition, Theorem 5.48 for quadratic character sums. The distribution follows by counting square roots (Lean handoff S15 and G1).

import Mathlib
open scoped BigOperators

theorem QuadraticShiftSums.shifted_square_character_distribution {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    let χ : K → ℤ := fun x => quadraticChar K (x ^ 2 - d)
    let count : ℤ → ℤ := fun j => ((Finset.univ.filter fun x => χ x = j).card : ℤ)
    (∑ x : K, χ x) = -1 ∧
    count 0 = quadraticChar K d + 1 ∧
    2 * count 1 = (Fintype.card K : ℤ) - count 0 - 1 ∧
    2 * count (-1) = (Fintype.card K : ℤ) - count 0 + 1 := by sorry
