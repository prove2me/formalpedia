-- Prove2me | Theorems.hex_9b.hex_f2.Thm_InteractionPictureSim_eq_12
-- name    : InteractionPictureSim.eq_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:06.875982+00:00
-- url     : https://prove2.me/theorems/9bf22b2a-fd0c-5a7d-ad92-6c46f8ce0460
-- title:
--   Eq. (12) — telescoping bound $\|\prod_jA_j-\prod_jB_j\|\le\sum_k(\prod_{j<k}\|A_j\|)\|A_k-B_k\|(\prod_{j>k}\|B_j\|)$
-- statement:
--   Let $R$ be a ring with a sub-multiplicative norm ($\|ab\|\le\|a\|\|b\|$), for instance bounded operators with the operator norm or $N\times N$ matrices with the spectral norm. For every $L\in\mathbb N$ and all $A_1,\dots,A_L,B_1,\dots,B_L\in R$,
--   $$\Bigl\|\prod_{j=1}^LA_j-\prod_{j=1}^LB_j\Bigr\|\le\sum_{k=1}^L\Bigl(\prod_{j=1}^{k-1}\|A_j\|\Bigr)\|A_k-B_k\|\Bigl(\prod_{j=k+1}^L\|B_j\|\Bigr),$$
--   the products $\prod_{j=1}^L A_j=A_1A_2\cdots A_L$ taken left to right.
--
--   Differences from the source:
--   - generalization: arbitrary bounded operators A_j, B_j with a sub-multiplicative norm, every positive integer L → any NormedRing R (a ring with a norm satisfying ‖ab‖ ≤ ‖a‖‖b‖), every L ∈ ℕ; reason: bounded operators with the operator norm and matrices with the spectral norm are normed rings, so the statement specializes to the source; L = 0 adds only the trivial case 0 ≤ 0
--   - encoding: indices j = 1, …, L → Fin L (indices 0, …, L − 1), products as List.ofFn A left to right; reason: Lean convention; same order A_1A_2⋯A_L
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, Telescoping product bound, Eq. (12) (Section III B, p. 5)

import Mathlib

namespace InteractionPictureSim

/-- **Eq. (12)** (Section III B, p. 5; restated as (A10)). In a ring with a sub-multiplicative
norm (e.g. bounded operators with the operator norm, or `N × N` matrices with the spectral
norm), for every `L` and all `A_1, …, A_L`, `B_1, …, B_L` (indices `0, …, L − 1` in Lean),
`‖A_1 ⋯ A_L − B_1 ⋯ B_L‖ ≤ Σ_{k=1}^L (Π_{j<k} ‖A_j‖) ‖A_k − B_k‖ (Π_{j>k} ‖B_j‖)`,
products taken left to right. -/
theorem eq_12 {R : Type*} [NormedRing R] (L : ℕ) (A B : Fin L → R) :
    ‖(List.ofFn A).prod - (List.ofFn B).prod‖ ≤
      ∑ k : Fin L, (∏ j ∈ Finset.univ.filter (fun j : Fin L => j < k), ‖A j‖) * ‖A k - B k‖ *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L => k < j), ‖B j‖) := by sorry

end InteractionPictureSim
