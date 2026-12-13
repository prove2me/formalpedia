-- Prove2me | Theorems.hex_be.hex_db.Thm_MagicSquares_TypeP_two_mul_pblock_const_of_isNaturalSq
-- name    : MagicSquares.TypeP.two_mul_pblock_const_of_isNaturalSq
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:43:05.680351+00:00
-- url     : https://prove2.me/theorems/bedbb49a-b288-513a-aede-a09dfc6645b4
-- title:
--   Naturalness determines the common cyclic block sum
-- statement:
--   Let $M$ be a zero-based natural square of order $n>0$, and assume $p>0$ and $p^2\mid n$. If every cyclic $p\times p$ block has the same undoubled sum $K$, then
--
--   $$
--   2K=p^2(n^2-1).
--   $$
--
--   Thus the common block sum is necessarily $p^2(n^2-1)/2$. The conclusion is stated in doubled natural-number form, avoiding further division in downstream proofs.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.3 tiling/total-sum step, pp. 8--9, https://arxiv.org/abs/1712.09600v1. The statement isolates the general counting step from the particular linear construction.

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

open Finset

variable {n p : ℕ}

theorem two_mul_pblock_const_of_isNaturalSq [NeZero n] (hp : 0 < p)
    (hdvd : p ^ 2 ∣ n) (M : Square n ℕ) (hnat : IsNaturalSq M) (K : ℕ)
    (hK : ∀ i j : ℕ, ∑ a ∈ range p, ∑ b ∈ range p,
      M (cyc (i + a)) (cyc (j + b)) = K) :
    2 * K = p ^ 2 * (n ^ 2 - 1) := by sorry

end TypeP
end MagicSquares
