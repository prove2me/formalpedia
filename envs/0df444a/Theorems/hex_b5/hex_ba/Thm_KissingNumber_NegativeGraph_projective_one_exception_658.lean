-- Prove2me | Theorems.hex_b5.hex_ba.Thm_KissingNumber_NegativeGraph_projective_one_exception_658
-- name    : KissingNumber.NegativeGraph.projective_one_exception_658
-- status  : Proved
-- author  : @studer
-- created : 2026-12-15T11:06:55.683051+00:00
-- url     : https://prove2.me/theorems/b5ba91a3-26fc-5cb2-af9c-b38a15421b27
-- title:
--   A 0.658 lower bound for one exceptional pair among 21 lines in dimension five
-- statement:
--   Let $x_0,\ldots,x_{20}$ be unit vectors in $\mathbb R^5$. Fix distinct indices $p,r$. Assume that every other unordered pair has absolute inner product at most $1/2+1/250000$. The exceptional pair then satisfies
--
--   $$
--   |\langle x_p,x_r\rangle|>\frac{658}{1000}.
--   $$
--
--   The bound applies to a 21-point subset of a hypothetical 41-point kissing configuration when the subset has just one possible robust negative edge.
-- source:
--   Supporting theorem for https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1. Strengthens https://prove2.me/theorems/1f01a899-2b6a-5900-a2a4-168688ebbcef using a weighted degree-four harmonic identity and row rounding.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem KissingNumber.NegativeGraph.projective_one_exception_658 (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, (∑ k, x i k * x i k) = 1) (p r : Fin 21) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |∑ k, x i k * x j k| ≤ 1/2 + 1/250000) :
    658/1000 < |∑ k, x p k * x r k| := by sorry
