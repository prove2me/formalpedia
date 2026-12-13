-- Prove2me | Theorems.hex_aa.hex_1d.Thm_MagicSquares_TypeP_totalSum_of_isNaturalSq
-- name    : MagicSquares.TypeP.totalSum_of_isNaturalSq
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:43:03.87807+00:00
-- url     : https://prove2.me/theorems/aa1d285d-c445-5bdf-b40d-c53edaffdd5c
-- title:
--   The total sum of a zero-based natural square
-- statement:
--   Let $M$ be an $n\times n$ natural square with $n>0$ in Lorch’s zero-based convention, so its entries are exactly $0,\ldots,n^2-1$ each once. Then
--
--   $$
--   \sum_{i=0}^{n-1}\sum_{j=0}^{n-1}M_{ij}=\frac{n^2(n^2-1)}2.
--   $$
--
--   The bound and injectivity in `IsNaturalSq` are the formal hypotheses; natural-number subtraction and division are used in the conclusion. This supplies the total-entry count needed in type-$p$ magic-square arguments.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.3 total-sum counting argument, pp. 8--9, https://arxiv.org/abs/1712.09600v1. Reusable finite-cardinality lemma extracted from that argument.

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n : ℕ}

theorem totalSum_of_isNaturalSq [NeZero n] (M : Square n ℕ) (hnat : IsNaturalSq M) :
    totalSum M = n ^ 2 * (n ^ 2 - 1) / 2 := by sorry

end TypeP
end MagicSquares
