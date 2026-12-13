-- Prove2me | Theorems.hex_af.hex_6e.Thm_MagicSquares_TypeP_LorchM_delta_certificate_v3
-- name    : MagicSquares.TypeP.LorchM_delta_certificate_v3
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:52:21.227068+00:00
-- url     : https://prove2.me/theorems/af6e169f-ae11-5260-b4b1-6e8cd782ce76
-- title:
--   Corrected equation (3) — $M\delta=e_0+e_r$ and nonvanishing coordinates
-- statement:
--   For every prime $p$ and every $r\ge2$, let $M$ be the corrected v3 Lorch matrix over $\mathbb Z/p$ and let $\delta$ be its alternating special vector. Then, in zero-based coordinates,
--
--   $$
--   M\delta=e_0+e_r,
--   \qquad\text{and}\qquad
--   \delta_k\ne0\quad(0\le k<2r).
--   $$
--
--   The two summands on the right are the basis vectors at coordinates $0$ and $r$, the zero-based forms of the source’s $e_1$ and $e_{r+1}$. This certificate retains both facts used by the complementary-orbit argument. The declaration concerns the source-faithful `LorchLinear_v3` correction ranges and signs, including the empty correction sums at $r=2$; it is not a restatement using either deprecated earlier definition.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), equation (3), p. 6, https://arxiv.org/abs/1712.09600v1. Zero-based reindexing uses j_one-based=k_zero-based+1; the correction guards are written as k+3<=r and r<=k with k+3<=2r to avoid truncated-subtraction boundary errors.

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem LorchM_delta_certificate_v3 (hr : 2 ≤ r) :
    (Matrix.mulVec (LorchM (p := p) r) (delta (p := p) r) =
      (Pi.single (⟨0, by omega⟩ : Fin (2 * r)) 1 +
        Pi.single (⟨r, by omega⟩ : Fin (2 * r)) 1)) ∧
      (∀ k : Fin (2 * r), delta (p := p) r k ≠ 0) := by sorry

end TypeP
end MagicSquares
