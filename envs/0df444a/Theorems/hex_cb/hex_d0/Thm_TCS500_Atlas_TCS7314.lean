-- Prove2me | Theorems.hex_cb.hex_d0.Thm_TCS500_Atlas_TCS7314
-- name    : TCS500.Atlas.TCS7314
-- status  : Proved
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:10.468684+00:00
-- url     : https://prove2.me/theorems/cbd05fed-23db-57eb-9483-118f898903d3
-- title:
--   Komlós conjecture (TCS-7314)
-- statement:
--   Is there a real constant $C>0$ such that for every pair of integers $m,n\ge1$ and every matrix $A\in\mathbb R^{m\times n}$ satisfying $\sum_{i=1}^m A_{ij}^2\le1$ for each $j\in\{1,\ldots,n\}$, there exists a single sign vector $x\in\{-1,1\}^n$ for which
--
--   $$
--   \max_{1\le i\le m}\left|\sum_{j=1}^n A_{ij}x_j\right|\le C?
--   $$
--
--    The constant must be independent of both dimensions and all matrix entries.
--
--   For a real vector $v=(v_1,\ldots,v_m)$, its Euclidean norm is $\|v\|_2=(\sum_i v_i^2)^{1/2}$, and its maximum-coordinate norm is $\|v\|_\infty=\max_i|v_i|$. The columns $v_1,\ldots,v_n$ of $A$ may be any vectors in $\mathbb R^m$ with $\|v_j\|_2\le1$, including zero vectors and vectors with negative or irrational entries. The signed sum is $Ax=\sum_j x_jv_j$, where every one of the $n$ coefficients is exactly $-1$ or $1$. Define the combinatorial discrepancy $\operatorname{disc}(A)=\min_{x\in\{-1,1\}^n}\|Ax\|_\infty$; this minimum is attained because there are finitely many sign vectors. The proposition asks for a universal upper bound on this number over all such matrices. The same chosen $x$ must satisfy every row inequality simultaneously, though it may depend on the full matrix. The column norm bound is individual, not an average across columns; there is no row norm, row-count, rank or sparsity restriction. All matrices are finite, with arbitrary positive dimensions. The task is existence of some finite constant, not determination of the optimal constant and not an algorithm for finding the signs. There is no bit encoding or computational-time restriction on the entries or the sign choice. A fractional vector in $[-1,1]^n$, a vector with unassigned zero coordinates, or independent choices of signs for different rows does not constitute the required witness.
--
--   Supply a complete mathematically correct proof checked in Lean of the proposition with a specified finite real constant $C>0$, or a Lean-checked proof of its logical negation: for every real $C>0$ there exist positive integers $m,n$ and a real matrix $A$ with all column Euclidean norms at most one, such that for every $x\in\{-1,1\}^n$ there is a row $i$ satisfying $|\sum_j A_{ij}x_j|>C$. Equivalently, a negative answer proves that these discrepancies are unbounded; the dimensions and matrix may depend on $C$, without an efficient construction requirement. A fixed finite lower bound on the necessary constant does not refute the conjecture. A bound that grows with a dimension, a partial coloring, or a result limited to sparse, random or nonnegative matrices does not prove the universal target. No optimization of the positive constant is required.
-- source:
--   TCS-7314, Komlós conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7314. Nikhil Bansal; Haotian Jiang Decoupling via Affine Spectral-Independence: Beck-Fiala and Komlós Bounds Beyond Banaszczyk, Original preprint submitted 5 August 2025; v2 submitted 9 September 2025. Full §1 pp. 1–3, especially Theorem 1.2 and the normalized Beck–Fiala implication. Extended abstract in STOC 2026, 432–442, DOI 10.1145/3798129.3800762; publication corroborated by the authors’ 2026 exposition and ESA bibliography. https://arxiv.org/abs/2508.03961v2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Komlos/KomlosCard.lean (TCS500.Komlos.P).

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
open scoped BigOperators

theorem TCS500.Atlas.TCS7314 :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) →
    ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧
      ∀ i, |∑ j, A i j * x j| ≤ C := by sorry
