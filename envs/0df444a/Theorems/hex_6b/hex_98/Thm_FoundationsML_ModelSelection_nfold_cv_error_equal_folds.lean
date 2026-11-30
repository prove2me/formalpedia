-- Prove2me | Theorems.hex_6b.hex_98.Thm_FoundationsML_ModelSelection_nfold_cv_error_equal_folds
-- name    : FoundationsML.ModelSelection.nfold_cv_error_equal_folds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:09:30.853463+00:00
-- url     : https://prove2.me/theorems/6b9831d3-633c-5441-b5fc-f81f904e1d39
-- title:
--   $n$-fold CV error with equal folds: $\widehat R_{CV}=\frac1{nk}\sum_{i,j}L_{ij}\in[0,1]$
-- statement:
--   The $n$-fold cross-validation error with equal fold sizes (Section 4.5).
--
--   Let a labeled sample be partitioned into $n\ge1$ folds of equal size $k=m/n\ge1$. For $i\in[n]$, let $h_i$ be the hypothesis trained on all folds but the $i$-th, and let $L_{ij}=L(h_i(x_{ij}),y_{ij})$ be its loss on the $j$-th point $(x_{ij},y_{ij})$ of fold $i$. The cross-validation error is
--   $$\widehat R_{CV}(\theta)=\frac1n\sum_{i=1}^n\frac1{k}\sum_{j=1}^{k}L_{ij}.$$
--   Then:
--
--   1. $$\widehat R_{CV}(\theta)=\frac1{nk}\sum_{i=1}^n\sum_{j=1}^kL_{ij},$$ the plain average of the $m=nk$ held-out losses;
--   2. if all losses lie in $[0,1]$ (e.g. the zero-one loss), then $\widehat R_{CV}(\theta)\in[0,1]$.
--
--   With equal fold sizes $m_i=m/n$, as is generally chosen in practice, every held-out point carries the same weight $1/m$ in the cross-validation error. For $n=m$ (leave-one-out, $k=1$), it is the average of the $m$ leave-one-out losses $L(h_i(x_i),y_i)$.
--
--   **Formalization Note.** The losses are given abstractly as an array $L:[n]\times[k]\to\mathbb R$; the statement is independent of how the hypotheses $h_i$ are trained.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (n-Fold cross-validation), p. 71, definition of R_CV(theta) and 'The folds are generally chosen to have equal size, that is m_i = m/n'

import Mathlib

open Finset

namespace FoundationsML.ModelSelection

/-- The `n`-fold cross-validation error with folds of equal size (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, p. 71): if each of the
`n` folds has `k` points and `L i j` is the loss of `h_i` on the `j`-th point of fold `i`, then
`R̂_CV = (1/n) Σ_i (1/k) Σ_j L i j = (1/(n k)) Σ_{i,j} L i j`, and `R̂_CV ∈ [0,1]` for losses in
`[0,1]`. -/
theorem nfold_cv_error_equal_folds (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (L : Fin n → Fin k → ℝ) :
    (1 / (n : ℝ)) * ∑ i, ((1 / (k : ℝ)) * ∑ j, L i j) =
        (1 / ((n : ℝ) * k)) * ∑ i, ∑ j, L i j ∧
      ((∀ i j, L i j ∈ Set.Icc (0 : ℝ) 1) →
        (1 / (n : ℝ)) * ∑ i, ((1 / (k : ℝ)) * ∑ j, L i j) ∈ Set.Icc (0 : ℝ) 1) := by sorry

end FoundationsML.ModelSelection
