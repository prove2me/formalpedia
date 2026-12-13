-- Prove2me | Theorems.hex_a9.hex_d5.Thm_MagicSquares_TypeP_lorch_lemma_4_1_v3
-- name    : MagicSquares.TypeP.lorch_lemma_4_1_v3
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:16:42.115506+00:00
-- url     : https://prove2.me/theorems/a9d58905-b936-58e3-873b-d347b2c03896
-- title:
--   Corrected Lemma 4.1 — nonsingularity and naturalness
-- statement:
--   For every prime $p$ and every $r\ge2$, the corrected v3 Lorch matrix over $\mathbb Z/p$ is nonsingular, and its inverse-location construction produces a zero-based natural square of order $p^r$:
--
--   $$
--   \det(\operatorname{LorchM}_r)\ne0
--   \qquad\text{and}\qquad
--   \operatorname{IsNaturalSq}(\operatorname{linSq}_r(\operatorname{LorchM}_r)).
--   $$
--
--   Naturalness means every entry is below $p^{2r}$ and distinct cells have distinct entries, hence the entries are exactly $0,\ldots,p^{2r}-1$ each once. This makes the total matrix inverse in the construction a genuine inverse and supplies the location-symbol bijection used later. The statement concerns only `Def_LorchLinear_v3`; it asserts no complementary, block or pandiagonal property by itself.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.1, p. 7, https://arxiv.org/abs/1712.09600v1. Restated for the source-faithful corrected v3 column operations with a fresh immutable declaration name.

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem lorch_lemma_4_1_v3 (hr : 2 ≤ r) :
    (LorchM (p := p) r).det ≠ 0 ∧
      IsNaturalSq (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares
