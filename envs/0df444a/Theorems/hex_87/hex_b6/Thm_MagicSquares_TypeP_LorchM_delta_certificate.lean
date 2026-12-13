-- Prove2me | Theorems.hex_87.hex_b6.Thm_MagicSquares_TypeP_LorchM_delta_certificate
-- name    : MagicSquares.TypeP.LorchM_delta_certificate
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:40:09.949093+00:00
-- url     : https://prove2.me/theorems/87b6d314-513e-5153-8973-85db8836d296
-- title:
--   Equation (3) — $M\delta=e_1+e_{r+1}$ and nonvanishing coordinates
-- statement:
--   For every prime $p$ and every $r\ge2$, Lorch's vector $\delta$ satisfies both $M\delta=e_1+e_{r+1}$ and $\delta_k\ne0$ in $\mathbb Z_p$ for every coordinate $k$. The equality is stated as an equality of length-$2r$ vectors with one nonzero coordinate at positions $0$ and $r$.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), equation (3), p. 6, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem LorchM_delta_certificate (hr : 2 ≤ r) :
    (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) =
      (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1)) ∧
      (∀ k : Fin (2 * r), delta (p := p) r k ≠ 0) := by sorry

end TypeP
end MagicSquares
