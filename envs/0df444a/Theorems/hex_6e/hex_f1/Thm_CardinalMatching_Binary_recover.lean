-- Prove2me | Theorems.hex_6e.hex_f1.Thm_CardinalMatching_Binary_recover
-- name    : CardinalMatching.Binary.recover
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:25:25.276054+00:00
-- url     : https://prove2.me/theorems/6ef11d0a-2499-5681-92bf-d74edee22e3a
-- title:
--   Recovering approximate prices in polynomial time from a bounded supporting system
-- statement:
--   For $n\ge8$, let $u$ be a rational matrix of utilities in $[0,1]$ and $y$ a nonnegative rational matrix with row sums at most one. Write
--   $$W_i=\sum_l u_{il}y_{il},\qquad d_{ij}=u_{ij}-W_i-6/n.$$
--   Suppose there exist real weights $a_i\in[1/4,5n^2]$ and prices $r_j\in[0,10n^2]$ satisfying
--   $$
--   \sum_j r_j y_{ij}\le1,\qquad 1+a_i d_{ij}\le r_j.
--   $$
--   There is a polynomial-time map of the two matrices which outputs a rational vector $s$ such that, for some real weights $b_i\ge 1/8$,
--   $$
--   s_j\ge-1/n,\qquad \sum_j s_j y_{ij}\le1+1/n,\qquad 1+b_i d_{ij}\le s_j+1/n
--   $$
--   for all agents and goods.
--
--   This is an auxiliary weak-feasibility algorithm for the price recovery step. It only requires the existence of a bounded real certificate. Its input consists solely of the utilities and the contracted allocation.
--
--   **Formalization Note** The map uses the framed matrix and vector encodings for the multitape polynomial-time calculus. The slack is intentional and can be absorbed by a common affine adjustment of prices.
-- source:
--   Tröbst and Vazirani, https://arxiv.org/pdf/2402.08851v6, §2.2, Steps 1–5 (pp. 8–14), Theorems 8 and 24 (p. 14, proofs). New auxiliary weak-feasibility variant of the price computation in the proof of Theorem 8, applied to CardinalMatching.contraction_certificate.

import Definitions.hex_78.hex_87.Def_CardinalMatching_Binary_Matrices
import Mathlib

namespace CardinalMatching.Binary
open Turing.MultiTapeTM

theorem recover :
    ∃ f : Mat × Mat → List ℚ, ComputableInPolyTime f (encPair eMat eMat) eVec ∧
    ∀ (n : ℕ) (u y : Fin n → Fin n → ℚ), 8 ≤ n → (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      (∀ i j, 0 ≤ y i j) → (∀ i, ∑ j, y i j ≤ 1) →
      (∃ a r : Fin n → ℝ, (∀ i, 1 / 4 ≤ a i ∧ a i ≤ 5 * (n : ℝ)^2) ∧
        (∀ j, 0 ≤ r j ∧ r j ≤ 10 * (n : ℝ)^2) ∧
        (∀ i, ∑ j, r j * (y i j : ℝ) ≤ 1) ∧
        ∀ i j, 1 + a i * ((u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) - 6 / (n : ℝ)) ≤ r j) →
      ∃ (r : Fin n → ℚ) (a : Fin n → ℝ), f (matrix u, matrix y) = vector r ∧
        (∀ i, 1 / 8 ≤ a i) ∧ (∀ j, -(1 / (n:ℝ)) ≤ (r j : ℝ)) ∧
        (∀ i, ∑ j, (r j : ℝ) * (y i j : ℝ) ≤ 1 + 1 / (n:ℝ)) ∧
        ∀ i j, 1 + a i * ((u i j : ℝ) - (∑ l, (u i l : ℝ) * (y i l : ℝ)) - 6 / (n : ℝ)) ≤
          (r j : ℝ) + 1 / (n:ℝ) := by sorry

end CardinalMatching.Binary
