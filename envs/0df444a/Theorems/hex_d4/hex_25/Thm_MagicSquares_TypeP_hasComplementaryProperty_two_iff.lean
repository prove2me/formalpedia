-- Prove2me | Theorems.hex_d4.hex_25.Thm_MagicSquares_TypeP_hasComplementaryProperty_two_iff
-- name    : MagicSquares.TypeP.hasComplementaryProperty_two_iff
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:39:03.24959+00:00
-- url     : https://prove2.me/theorems/d425a20d-c65b-5979-8fc5-50156f1c235e
-- title:
--   At $p=2$, complementary pairs sum to $n^2-1$
-- statement:
--   For a square $M$ of order $n>0$, `HasComplementaryProperty 2 M` is equivalent to the condition that, at every $(i,j)$, the sum $M_{ij}+M_{i+n/2,j+n/2}$ is $n^2-1$. This specializes the type-$p$ complementary property to the classical most-perfect case.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), §1, pp. 1--2, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

theorem hasComplementaryProperty_two_iff [NeZero n] (M : Square n ℕ) :
    HasComplementaryProperty (n := n) 2 M ↔
      ∀ i j : ℕ, M (cyc i) (cyc j) + M (cyc (i + n / 2)) (cyc (j + n / 2)) = n ^ 2 - 1 := by sorry

end TypeP
end MagicSquares
