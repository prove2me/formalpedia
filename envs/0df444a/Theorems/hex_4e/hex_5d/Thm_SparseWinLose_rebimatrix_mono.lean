-- Prove2me | Theorems.hex_4e.hex_5d.Thm_SparseWinLose_rebimatrix_mono
-- name    : SparseWinLose.rebimatrix_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:41.684167+00:00
-- url     : https://prove2.me/theorems/4e5ddc27-d7b6-5b03-a88a-030d99d565dd
-- title:
--   Smaller approximation makes $\varepsilon$-ReBimatrix harder
-- statement:
--   Let $\varepsilon_1,\varepsilon_2:\mathbb N\to\mathbb R$ be approximation functions with
--
--   $$
--   \varepsilon_2(m)\le\varepsilon_1(m)\qquad\text{for every } m\ge1 .
--   $$
--
--   Then the $\varepsilon_1$-ReBimatrix problem reduces in polynomial time to the $\varepsilon_2$-ReBimatrix problem (Definition 5.2).
--
--   The reduction is the identity on instances and on answers: both problems have the same instances, the $m\times m$ games of Definition 5.2, and an $\varepsilon_2(m)$-WSNE is an $\varepsilon_1(m)$-WSNE because every well-supportedness inequality only gets weaker when the slack grows. So hardness of $\varepsilon$-ReBimatrix for one approximation function transfers to every pointwise smaller one; this is how a hardness result such as Theorem 2 extends from a threshold value of $\varepsilon$ to all smaller values.
--
--   **Formalization Note** `ReBimatrix ε` is the search problem of `Definitions.Def_SparseWinLose_SearchProblems`; `CardinalMatching.SearchReduces` is the public polynomial-time search reduction.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Definition 5.2 and Theorem 2, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

theorem rebimatrix_mono (ε₁ ε₂ : ℕ → ℝ) (h : ∀ m : ℕ, 1 ≤ m → ε₂ m ≤ ε₁ m) :
    CardinalMatching.SearchReduces (ReBimatrix ε₁) (ReBimatrix ε₂) := by sorry

end SparseWinLose
