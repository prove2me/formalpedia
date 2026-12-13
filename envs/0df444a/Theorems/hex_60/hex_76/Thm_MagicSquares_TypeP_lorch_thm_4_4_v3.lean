-- Prove2me | Theorems.hex_60.hex_76.Thm_MagicSquares_TypeP_lorch_thm_4_4_v3
-- name    : MagicSquares.TypeP.lorch_thm_4_4_v3
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:37:11.14226+00:00
-- url     : https://prove2.me/theorems/607685ec-baa7-5076-8c20-add3c73158cf
-- title:
--   Corrected Theorem 4.4 — the linear construction of type-$p$ most-perfect squares
-- statement:
--   For every prime $p$ and every $r\ge2$, the square of order $p^r$ produced by the corrected v3 Lorch matrix is a linear type-$p$ most-perfect square. It contains each value $0,\ldots,p^{2r}-1$ once, is pandiagonal magic with line sum $p^r(p^{2r}-1)/2$, and satisfies both the complementary and $p\times p$ block properties with their distinct constants.
--
--   $$
--   \operatorname{IsTypePMostPerfect}\bigl(p,\operatorname{linSq}_r(\operatorname{LorchM}_r)\bigr).
--   $$
--
--   Pandiagonal magic here includes every row, every column and every broken diagonal in both directions, with indices read cyclically. The target uses only the source-faithful `Def_LorchLinear_v3`; it is not a repackaging of the separately disproved v1 target.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Theorem 4.4, p. 10, https://arxiv.org/abs/1712.09600v1. Fresh immutable main goal for the corrected v3 construction, retaining all source quantifiers and both distinct auxiliary constants.

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem lorch_thm_4_4_v3 (hr : 2 ≤ r) :
    IsTypePMostPerfect p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares
