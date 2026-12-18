-- Prove2me | Theorems.hex_bb.hex_30.Thm_SparseWinLose_lemma_6
-- name    : SparseWinLose.lemma_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:59.483815+00:00
-- url     : https://prove2.me/theorems/bb3017e4-0870-5af3-9bbd-df18d0267e8e
-- title:
--   Lemma 6: type one simulation, $B'^\top$ is $B^\top$ plus rows and columns with one 1
-- statement:
--   For every $n\times m$ matrix $B$ and every $k\le m$, the matrix $B'$ of the type one single column simulation differs from $B$ only by inserted rows and columns (order-preserving), each $\{0,1\}$-valued with exactly one 1. Equivalently, $(B')^\top$ differs from $B^\top$ only by adding rows and columns that contain one 1.
--
--   Differences from the source:
--   - encoding: $(B')^\top$ versus $B^\top$ → $B'$ versus $B$, with order-preserving row and column embeddings on which $B'$ agrees with $B$; reason: adding rows and columns to $B^\top$ is adding columns and rows to $B$
--   - generalization: §6.1's input class and column order → every real $B$ and every $k\le m$; reason: the shape of $B'$ does not depend on $A$ or on the values of $B$; the paper's inputs are a special case
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 6, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 6** (arXiv:2602.18380v2, Lemma 6, p. 16 (PDF 18)): "The matrix (B′)ᵀ differs from Bᵀ only
by adding rows and columns that contain one 1."

For every `n × m` matrix `B` and `k ≤ m`, `B′ = TypeOne.simB k B` is `B` with rows and columns
inserted (order-preserving), each inserted row and column being `{0, 1}`-valued with exactly one 1
(`ExtendsBy (· = 1)`).

**Formalization Note** Adding rows and columns to `Bᵀ` is adding columns and rows to `B`, so the
statement is on `B` and `B′`. "Differs only by adding" is an order-preserving embedding on which
`B′` agrees with `B`. The lemma holds for every real `B` and every `k ≤ m`, without the input class
and the column order of §6.1 (generalization). -/
theorem lemma_6 (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : k ≤ m) :
    ExtendsBy (· = 1) B (TypeOne.simB k B) := by sorry

end SparseWinLose
