-- Prove2me | Theorems.hex_74.hex_35.Thm_IDPDilation_block_diagonal_idp
-- name    : IDPDilation.block_diagonal_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:31.596387+00:00
-- url     : https://prove2.me/theorems/74355725-31ec-57d9-966d-a067939211e3
-- title:
--   Block-diagonal matrices inherit the IDP after dilation from their blocks
-- statement:
--   Let $D_1\in\mathbb Z^{m_1\times n_1}$, $D_2\in\mathbb Z^{m_2\times n_2}$, $b_1\in\mathbb Z^{m_1}$, $b_2\in\mathbb Z^{m_2}$ and $M\in\mathbb Z_{\ge0}$. Suppose both dilated polyhedra
--
--   $$M\cdot\{x_1\in\mathbb R^{n_1}_{\ge0}:D_1x_1=b_1\}\quad\text{and}\quad M\cdot\{x_2\in\mathbb R^{n_2}_{\ge0}:D_2x_2=b_2\}$$
--
--   have the integer decomposition property. Then so does the dilated polyhedron of the block-diagonal matrix:
--
--   $$M\cdot\Big\{x\in\mathbb R^{n_1+n_2}_{\ge0}:\begin{bmatrix}D_1&0\\0&D_2\end{bmatrix}x=\begin{bmatrix}b_1\\b_2\end{bmatrix}\Big\}.$$
--
--   This is the case $r=0$ in the proof of Corollary 13 of Ligthart: 'if $r=0$, then $A$ is block-diagonal and it suffices to show that all $D_i$ have the IDP after an $f(d)$-dilation'. Applied repeatedly, it reduces block-diagonal matrices with any number of blocks to their blocks.
--
--   **Formalization Note** The block-diagonal matrix is `Matrix.fromBlocks D₁ 0 0 D₂`, reindexed from sum types to `Fin (m₁+m₂)` × `Fin (n₁+n₂)` via `finSumFinEquiv`, and the right-hand side is `Fin.append b₁ b₂`. The IDP is the platform predicate `HasIDP`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Corollary 13, p. 13: 'Additionally, if r = 0, then A is block-diagonal and it suffices to show that all D_i have the IDP after an f(d)-dilation.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem block_diagonal_idp {m₁ m₂ n₁ n₂ : ℕ} (D₁ : Matrix (Fin m₁) (Fin n₁) ℤ)
    (D₂ : Matrix (Fin m₂) (Fin n₂) ℤ) (b₁ : Fin m₁ → ℤ) (b₂ : Fin m₂ → ℤ) (M : ℕ)
    (h₁ : HasIDP ((M : ℝ) • {x : Fin n₁ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₁ i j : ℝ) * x j) = castVec b₁}))
    (h₂ : HasIDP ((M : ℝ) • {x : Fin n₂ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₂ i j : ℝ) * x j) = castVec b₂})) :
    HasIDP ((M : ℝ) • {x : Fin (n₁ + n₂) → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, ((Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks D₁ 0 0 D₂)) i j : ℝ) * x j) = castVec (Fin.append b₁ b₂)}) := by
  sorry

end IDPDilation
