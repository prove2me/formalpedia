-- Prove2me | Theorems.hex_7c.hex_c7.Thm_GraverBound_balance_solutions
-- name    : GraverBound.balance_solutions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:44.060937+00:00
-- url     : https://prove2.me/theorems/7cc73079-a6e7-5c4d-aabb-2f378d7253d1
-- title:
--   Balancing integer solutions around their average (Ligthart, Lemma 11)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ and $U\in\mathbb Z_{\ge 0}$. Assume that every integral kernel element $x$ of $A$ is a sum of integral kernel elements that are conformal to $x$ and have sup-norm at most $U$. This is the case when the $\ell_\infty$-Graver complexity satisfies $g_\infty(A)\le U$.
--
--   Let $k\ge 0$ and let $y_1,\dots,y_k\in\mathbb Z^n$ be solutions of $Ay_j=c$ for a common right-hand side $c$. Write $S=\sum_i y_i$ for their sum, so that $x^*=S/k$ is their average. Then there are $\hat y_1,\dots,\hat y_k\in\mathbb Z^n$ with the following properties.
--
--   1. $A\hat y_j=c$ for all $j$.
--   2. $\sum_j\hat y_j=\sum_j y_j$.
--   3. Every $\hat y_j$ is close to the average, in the cleared-denominator form $$|k\,\hat y_{j,t}-S_t|\le kU\quad\text{for all }j,t,$$ that is, $\|\hat y_j-x^*\|_\infty\le U$ when $k>0$.
--   4. Coordinatewise lower bounds are preserved: if $\ell\le y_{i,t}$ for all $i$, then $\ell\le\hat y_{j,t}$ for all $j$.
--
--   The lemma lets one replace an arbitrary decomposition of a solution into $k$ solutions by a balanced one with bounded deviations. This is a key step in proving the integer decomposition property after dilation for $n$-fold matrices.
--
--   **Formalization Note** The conformal-decomposition hypothesis is stated explicitly instead of through the Graver basis. The deviation bound is multiplied by $k$ to stay in $\mathbb Z$. Property 4 is the part of Ligthart's refinement relation $\prec_r$ that is used later; it gives nonnegativity of the balanced solutions.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 10, Lemma 11 (balancing lemma); the hypothesis on A is the conformal decomposition provided by the ℓ∞-Graver complexity g∞(A) ≤ U.

import Mathlib

open Matrix

namespace GraverBound

theorem balance_solutions {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ)
    (hA : ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * x j ∧ |g j| ≤ |x j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧
        gs.sum = x)
    (k : ℕ) (ys : Fin k → τ → ℤ) (c : ρ → ℤ) (hc : ∀ j, A *ᵥ ys j = c) :
    ∃ ys' : Fin k → τ → ℤ, (∀ j, A *ᵥ ys' j = c) ∧ ∑ j, ys' j = ∑ j, ys j ∧
      (∀ j t, |(k : ℤ) * ys' j t - ∑ i, ys i t| ≤ (k : ℤ) * U) ∧
      (∀ t (lo : ℤ), (∀ i, lo ≤ ys i t) → ∀ j, lo ≤ ys' j t) := by sorry

end GraverBound
