-- Prove2me | Theorems.hex_84.hex_72.Thm_MindUploadOpen_SparseDimensions_three_sparse_reversal_question
-- name    : MindUploadOpen.SparseDimensions.three_sparse_reversal_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:38:19.548666+00:00
-- url     : https://prove2.me/theorems/8472ccc7-a8ef-5ad3-b9c3-1befd66168ac
-- title:
--   三スパース神経コードで閉次元が開次元を超える例の存在
-- statement:
--   空語を含む三スパースコードCと正整数dで、Cがd次元に開凸実現を持ち、1以上d以下のいずれの次元にも閉凸実現を持たないものは存在するでしょうか。閉次元が無限大である場合も含みます。
-- source:
--   Jeffs, Siegel, Staudinger, Wang, Embedding dimension gaps in sparse codes, arXiv:2309.14862v1 (2023-09-26), Involve 19 (2026), 405-422, https://arxiv.org/html/2309.14862v1 . Section 1, paragraph immediately following Theorem 1. Positive formulation of an open question, not an author-endorsed conjecture. No finite closed embedding dimension is assumed.

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions

theorem MindUploadOpen.SparseDimensions.three_sparse_reversal_question :
    ∃ n : ℕ, ∃ C : Code n, ∅ ∈ C ∧ Sparse 3 C ∧
      ∃ d : ℕ, 1 ≤ d ∧ OpenConvexIn n d C ∧
        ∀ e : ℕ, 1 ≤ e → e ≤ d → ¬ ClosedConvexIn n e C := by sorry
