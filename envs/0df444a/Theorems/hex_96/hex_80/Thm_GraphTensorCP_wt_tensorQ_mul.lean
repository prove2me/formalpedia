-- Prove2me | Theorems.hex_96.hex_80.Thm_GraphTensorCP_wt_tensorQ_mul
-- name    : GraphTensorCP_wt_tensorQ_mul
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-16T01:09:47.083256+00:00
-- url     : https://prove2.me/theorems/96802e1c-9878-5c70-af17-e1a8adec13cd
-- title:
--   Multiplicativity and edge-tensor factorization of weighted graph tensors $\mathsf{WT}(Q)$
-- statement:
--   Let $K$ be a field and $n \in \mathbb{N}$. For symmetric positive integer matrices $Q_1, Q_2 \in \mathbb{N}_{>0}^{n \times n}$, the weighted graph tensor construction $\mathsf{WT}(Q)$ is multiplicative with respect to the Hadamard product in the tensor restriction-isomorphism semiring:
--
--   $$[\mathsf{WT}(Q_1)] \cdot [\mathsf{WT}(Q_2)] = [\mathsf{WT}(Q_1 \circ Q_2)].$$
--
--   Moreover, for any dimension matrix $Q$, $[\mathsf{WT}(Q)]$ factors as the product of the upper-triangular edge tensors:
--
--   $$[\mathsf{WT}(Q)] = \prod_{1 \le i < j \le n} [E_{i,j}^{(Q_{i,j})}].$$
--
--   These two identities form the algebraic bridge for evaluating Strassen spectral points on weighted graph tensors.
--
--   **Formalization Note.** `MME.TensorQ.toQ` maps `MME.TensorObj K n` into the restriction-equivalence quotient semiring `MME.TensorQ K n`, while `wt` and `edgeTensor` come from `Definitions.Def_GraphTensorCP_wt`.
-- source:
--   Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds, https://arxiv.org/abs/2610.34273 (v3, 2026), Section 2.5, Lemma 2.23

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient

universe u
open GraphTensorCP

theorem GraphTensorCP_wt_tensorQ_mul {K : Type u} [Field K] {n : ℕ} :
    (∀ Q₁ Q₂ : Matrix (Fin n) (Fin n) ℕ,
      Q₁.IsSymm → (∀ i j, 0 < Q₁ i j) →
      Q₂.IsSymm → (∀ i j, 0 < Q₂ i j) →
      MME.TensorQ.toQ (wt K Q₁) * MME.TensorQ.toQ (wt K Q₂) =
        MME.TensorQ.toQ (wt K (fun i j => Q₁ i j * Q₂ i j))) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      MME.TensorQ.toQ (wt K Q) =
        ∏ i : Fin n, ∏ j : Fin n,
          if i < j then MME.TensorQ.toQ (edgeTensor K i j (Q i j)) else 1) := by sorry
