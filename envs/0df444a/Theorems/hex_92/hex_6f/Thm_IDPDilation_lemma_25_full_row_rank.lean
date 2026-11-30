-- Prove2me | Theorems.hex_92.hex_6f.Thm_IDPDilation_lemma_25_full_row_rank
-- name    : IDPDilation.lemma_25_full_row_rank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:38.859763+00:00
-- url     : https://prove2.me/theorems/926f8eee-a677-533b-8589-53c7f275ffca
-- title:
--   Lemma 25 of [Lig26]: $B=[\mathbf 1^\top;A]$ has full row rank and $(2\Delta+1)^m$ columns
-- statement:
--   Let $m\ge0$ and $\Delta\ge1$, and let $A\in\mathbb Z^{m\times n}$ be the matrix whose columns are precisely all vectors of $\{-\Delta,\dots,\Delta\}^m$. Let
--
--   $$B=\begin{bmatrix}\mathbf 1^\top\\ A\end{bmatrix},$$
--
--   so that the columns of $B$ are the vectors $(1,a)$ with $a\in\{-\Delta,\dots,\Delta\}^m$. Then:
--
--   1. the columns of $B$ span $\mathbb R^{m+1}$, i.e. $B$ has full row rank $m+1$;
--   2. $B$ has $n=(2\Delta+1)^m$ columns.
--
--   The proof of Lemma 25 of [Lig26] uses full row rank to apply Carathéodory's theorem: every $e\in\operatorname{cone}B$ lies in the cone of an invertible $(m+1)\times(m+1)$ submatrix. The column count $n$ enters the constant $N''=(m+1)(n+1)N'$.
--
--   **Formalization Note** Columns are indexed by $\kappa\in\{0,\dots,2\Delta\}^m$ (`Fin m → Fin (2Δ+1)`), with column $(1,\kappa-\Delta)$; full row rank is stated as the real span of the columns being everything.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 33, proof of Lemma 25: 'We augment the matrix A by adding the transpose of the all ones vector 1 to it as a new row and obtain B = [1^T; A]. Note that B has full row-rank and n = (2∆ + 1)^m = O(∆)^m columns.' Here A ∈ Z^{m×n} has precisely all vectors of {−∆, ..., ∆}^m as its columns (Lemma 25 statement).

import Mathlib

namespace IDPDilation

theorem lemma_25_full_row_rank (m Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Submodule.span ℝ (Set.range (fun κ : Fin m → Fin (2 * Δ + 1) =>
      (Fin.cons (1 : ℝ) (fun i => ((κ i : ℕ) : ℝ) - (Δ : ℝ)) : Fin (m + 1) → ℝ))) = ⊤ ∧
    Fintype.card (Fin m → Fin (2 * Δ + 1)) = (2 * Δ + 1) ^ m := by sorry

end IDPDilation
