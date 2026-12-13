-- Prove2me | Theorems.hex_bd.hex_af.Thm_MagicSquares_TypeP_off_diagonal_magic_of_complementary_pblock
-- name    : MagicSquares.TypeP.off_diagonal_magic_of_complementary_pblock
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:39:47.063536+00:00
-- url     : https://prove2.me/theorems/bdaf1dd3-861e-5fcb-ae5a-dc05aaa27a14
-- title:
--   Proposition 2.2 — all broken off-diagonals have the magic sum
-- statement:
--   Assume $p\ge2$ and $p^2\mid n$, and let $M$ be a natural square with the complementary and $p\times p$ properties. Then every broken anti-diagonal of $M$ has sum $n(n^2-1)/2$. The conclusion concerns the full cyclic anti-diagonal family, while the input properties retain their exact constants.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Proposition 2.2 and its pp. 3--4 off-diagonal argument, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

theorem off_diagonal_magic_of_complementary_pblock [NeZero n] (hp : 2 ≤ p)
    (hdvd : p ^ 2 ∣ n) (M : Square n ℕ) (hnat : IsNaturalSq M)
    (hcomp : HasComplementaryProperty p M) (hblk : HasPBlockProperty p M) :
    ∀ k : Fin n, brokenAntiDiagSum M k = n * (n ^ 2 - 1) / 2 := by sorry

end TypeP
end MagicSquares
