-- Prove2me | Theorems.hex_d4.hex_68.Thm_GraphTensorCP_flatteningRank_kron
-- name    : GraphTensorCP_flatteningRank_kron
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-16T01:09:47.044391+00:00
-- url     : https://prove2.me/theorems/d4680e4e-02c9-55cb-a777-697d4256a5d2
-- title:
--   Multiplicativity of flattening rank under tensor Kronecker product
-- statement:
--   Let $K$ be a field, $d \in \mathbb{N}$, and let $\sigma = (S, S^c)$ be a nontrivial bipartition of $\{1, \dots, d\}$. For any two order-$d$ tensors $X$ and $Y$ over $K$, the flattening rank across the cut $\sigma$ is multiplicative under the Kronecker tensor product:
--
--   $$\mathrm{FR}_S(X \otimes Y) = \mathrm{FR}_S(X)\,\mathrm{FR}_S(Y).$$
--
--   This identity enables lower bounds on asymptotic tensor rank via cut flattenings of Kronecker powers.
--
--   **Formalization Note.** `MME.flatteningRank` denotes the matrix rank of the flattening map across `σ : MME.Split (Fin d)` and `MME.TensorObj.kron` is the Kronecker product on `MME.TensorObj K d`.
-- source:
--   Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds, https://arxiv.org/abs/2610.34273 (v3, 2026), Section 2.4 & Appendix A (Lemma 2.21 / Definition A.1)

import Mathlib
import Definitions.hex_95.hex_78.Def_mme_flattening

universe u

theorem GraphTensorCP_flatteningRank_kron {K : Type u} [Field K] {d : ℕ}
    (σ : MME.Split (Fin d)) (X Y : MME.TensorObj K d) :
    MME.flatteningRank σ (MME.TensorObj.kron X Y) =
      MME.flatteningRank σ X * MME.flatteningRank σ Y := by sorry
