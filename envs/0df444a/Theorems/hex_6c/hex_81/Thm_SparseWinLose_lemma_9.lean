-- Prove2me | Theorems.hex_6c.hex_81.Thm_SparseWinLose_lemma_9
-- name    : SparseWinLose.lemma_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:24.802486+00:00
-- url     : https://prove2.me/theorems/6c81c2cc-c19d-55eb-ba19-7092ad48882d
-- title:
--   Lemma 9: dual simulation, $B'^\top$ is $B^\top$ plus rows and columns with at most two 1s (corrected: $B^\top$ for $B$)
-- statement:
--   For every $n\times m$ matrix $B$ and every $k$ with $2k\le m$, the matrix $B'$ of the dual column simulation differs from $B$ only by inserted rows and columns (order-preserving), each $\{0,1\}$-valued with at most two 1s. Equivalently, $(B')^\top$ differs from $B^\top$ only by adding rows and columns that have at most two 1s.
--
--   Differences from the source:
--   - correction: "(B′)ᵀ differs from B" → $(B')^\top$ differs from $B^\top$; reason: typo: Lemma 6 compares $(B')^\top$ with $B^\top$, and only $B^\top$ has the shape of $(B')^\top$ minus added lines
--   - encoding: $(B')^\top$ versus $B^\top$ → $B'$ versus $B$, with order-preserving row and column embeddings on which $B'$ agrees with $B$; reason: adding rows and columns to $B^\top$ is adding columns and rows to $B$
--   - generalization: §6.2's input class and row order → every real $B$ and every $k$ with $2k\le m$; reason: the shape of $B'$ does not depend on $A$ or on the values of $B$; the paper's inputs are a special case
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 9, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 9** (arXiv:2602.18380v2, Lemma 9, p. 18 (PDF 20)), corrected: "(B′)ᵀ differs from B only
by adding rows and columns that have at most two 1s."

For every `n × m` matrix `B` and `k` with `2k ≤ m`, `B′ = Dual.simB k B` is `B` with rows and columns
inserted (order-preserving), each inserted row and column being `{0, 1}`-valued with at most two 1s
(`ExtendsBy (· ≤ 2)`).

**Formalization Note**
* Correction (typo): printed "(B′)ᵀ differs from B"; Lemma 6 compares `(B′)ᵀ` with `Bᵀ`, and
  `(B′)ᵀ` has the shape of `Bᵀ`, so `Bᵀ` is meant. Adding rows and columns to `Bᵀ` is adding columns
  and rows to `B`, so the statement is on `B` and `B′`.
* Generalization: it holds for every real `B` and every `k` with `2k ≤ m`, without the stage 2
  class and the row order of §6.2. -/
theorem lemma_9 (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : 2 * k ≤ m) :
    ExtendsBy (· ≤ 2) B (Dual.simB k B) := by sorry

end SparseWinLose
