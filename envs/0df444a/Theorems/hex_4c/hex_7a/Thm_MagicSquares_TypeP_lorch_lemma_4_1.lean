-- Prove2me | Theorems.hex_4c.hex_7a.Thm_MagicSquares_TypeP_lorch_lemma_4_1
-- name    : MagicSquares.TypeP.lorch_lemma_4_1
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:41:04.115112+00:00
-- url     : https://prove2.me/theorems/4c7ae0ab-072b-5fed-9b09-8922b30771a9
-- title:
--   Lemma 4.1 — nonsingularity and naturalness
-- statement:
--   For every prime $p$ and every $r\ge2$, Lorch's matrix has nonzero determinant over $\mathbb Z_p$, and the constructed array of order $p^r$ is a natural square: each entry is below $p^{2r}$ and the map from locations to entries is injective. Together these assertions give the correctness of the location-symbol inversion used in the construction.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.1, p. 7, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem lorch_lemma_4_1 (hr : 2 ≤ r) :
    (LorchM (p := p) r).det ≠ 0 ∧
      IsNaturalSq (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares
