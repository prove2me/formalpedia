-- Prove2me | Theorems.hex_7f.hex_b0.Thm_FullHolant_Supplement_lemma_F_6_12_arity_descent
-- name    : FullHolant.Supplement.lemma_F_6_12_arity_descent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:39.761635+00:00
-- url     : https://prove2.me/theorems/7fb07660-fc85-56b8-be13-15b2a09d8855
-- title:
--   Lemma F.6.12 (termination) — arity descent by two bounds the recursion depth, and finite branching bounds the number of factors
-- statement:
--   This lemma isolates the counting behind the termination of the recursive contraction and factor-extraction procedure.
--
--   1. **Depth bound.** Let $a_0, a_1, \dots$ be the arities along a chain of factors, each produced from the previous one, with
--   $$a_{k+1} + 2 \le a_k \qquad (k < L).$$
--   Then $2L \le a_0$, so every chain from a factor of arity $a_0$ has length at most $a_0/2$.
--   2. **Level sizes.** If $N_k$ is the number of factors produced at recursion depth $k$, and each factor produces at most $b$ factors at the next depth ($N_{k+1} \le b\,N_k$), then
--   $$N_k \le N_0\, b^k .$$
--   3. **Total count.** If moreover no factor occurs below depth $D$ ($N_k = 0$ for $k > D$), then the total number of factors produced is finite:
--   $$\sum_{k} N_k \le N_0 \sum_{k=0}^{D} b^k .$$
--
--   In Lemma F.6.12, each nonbinary factor has finitely many processing choices (ordered variable pairs, group representatives and kernel orientations). Every newly produced nonbinary factor has arity at most its parent's arity minus two. Items 1–3 show that the recursion has bounded depth and produces only finitely many factors, so it reaches one of the three stated outcomes.
--
--   **Formalization Note.** Arities and level counts are natural-number sequences. The total in item 3 is bounded uniformly over all finite truncations $\sum_{k<K} N_k$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.12 ('There are finitely many initial factors and finitely many choices at each step. Every newly produced nonbinary factor has arity at most the arity of its parent minus two. The recursive depth is therefore bounded, so only finitely many factors and contraction choices occur ... Thus the recursion terminates by arity descent'), p.F-36 (PDF p.54).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FullHolant.Supplement

theorem lemma_F_6_12_arity_descent :
    (∀ (a : ℕ → ℕ) (L : ℕ), (∀ k < L, a (k + 1) + 2 ≤ a k) → 2 * L ≤ a 0) ∧
    (∀ (N : ℕ → ℕ) (b : ℕ), (∀ k, N (k + 1) ≤ b * N k) → ∀ k, N k ≤ N 0 * b ^ k) ∧
    (∀ (N : ℕ → ℕ) (b D : ℕ), (∀ k, N (k + 1) ≤ b * N k) → (∀ k, D < k → N k = 0) →
      ∀ K, ∑ k ∈ Finset.range K, N k ≤ N 0 * ∑ k ∈ Finset.range (D + 1), b ^ k) := by sorry

end FullHolant.Supplement
