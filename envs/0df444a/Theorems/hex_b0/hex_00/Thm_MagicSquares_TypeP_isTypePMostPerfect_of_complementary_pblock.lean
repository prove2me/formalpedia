-- Prove2me | Theorems.hex_b0.hex_00.Thm_MagicSquares_TypeP_isTypePMostPerfect_of_complementary_pblock
-- name    : MagicSquares.TypeP.isTypePMostPerfect_of_complementary_pblock
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:41:41.528777+00:00
-- url     : https://prove2.me/theorems/b000aed7-aaaf-5494-b84f-885c0952d115
-- title:
--   Proposition 2.2 — characterization of type-$p$ most-perfect squares
-- statement:
--   Suppose $p\ge2$ and $p^2\mid n$. If a natural square $M$ of order $n$ has both the complementary property and the $p\times p$ property, then $M$ is type-$p$ most-perfect: it is a pandiagonal magic square with sum $n(n^2-1)/2$ and retains those two properties and its naturalness. This is a universal characterization result, not a verification of one constructed example.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Proposition 2.2, p. 3, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

theorem isTypePMostPerfect_of_complementary_pblock [NeZero n] (hp : 2 ≤ p)
    (hdvd : p ^ 2 ∣ n) (M : Square n ℕ) (hnat : IsNaturalSq M)
    (hcomp : HasComplementaryProperty p M) (hblk : HasPBlockProperty p M) :
    IsTypePMostPerfect p M := by sorry

end TypeP
end MagicSquares
