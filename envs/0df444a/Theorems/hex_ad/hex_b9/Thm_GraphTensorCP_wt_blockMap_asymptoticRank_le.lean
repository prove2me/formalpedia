-- Prove2me | Theorems.hex_ad.hex_b9.Thm_GraphTensorCP_wt_blockMap_asymptoticRank_le
-- name    : GraphTensorCP_wt_blockMap_asymptoticRank_le
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-16T01:09:46.881565+00:00
-- url     : https://prove2.me/theorems/adb9575d-a0cc-5bea-aae6-7b45c82d6233
-- title:
--   Leg-grouping asymptotic rank bound for blow-up complete-graph tensors
-- statement:
--   Let $K$ be a field, $n \in \mathbb{N}$, and let $b : \{1, \dots, n\} \to \mathbb{N}$ satisfy $B = \sum_{i=1}^n b_i \ge 2$. Define the dimension matrix $Q^{(b)}$ by $Q^{(b)}_{i,i} = 1$ and $Q^{(b)}_{i,j} = 2^{b_i b_j}$ for $i \ne j$. Grouping the $B$ vertex legs of the complete graph tensor $\mathsf{GT}_2(K_B)$ into $n$ blocks of sizes $b_1, \dots, b_n$ produces $\mathsf{WT}(Q^{(b)})$ as a restriction, giving
--
--   $$\tilde{R}_K(\mathsf{WT}(Q^{(b)})) \le \tilde{R}_K(\mathsf{GT}_2(K_B)).$$
--
--   **Formalization Note.** `wt` and `graphDim` are defined in `Definitions.Def_GraphTensorCP_wt`, and `MME.tensorAsymptoticRank` in `Definitions.Def_mme_tensor_rank`.
-- source:
--   Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds, https://arxiv.org/abs/2610.34273 (v3, 2026), Section 5.1, Proof of Lemma 5.1

import Mathlib
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_30.hex_20.Def_mme_tensor_rank

universe u
open GraphTensorCP

theorem GraphTensorCP_wt_blockMap_asymptoticRank_le {K : Type u} [Field K] {n : ℕ}
    (b : Fin n → ℕ) (hb : 2 ≤ ∑ i, b i) :
    MME.tensorAsymptoticRank
      (wt K (fun i j => if i = j then 1 else 2 ^ (b i * b j))) ≤
    MME.tensorAsymptoticRank
      (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ i, b i))) 2)) := by sorry
