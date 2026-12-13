-- Prove2me | Theorems.hex_a4.hex_08.Thm_MagicSquares_TypeP_linSq_hasPBlockProperty_v3
-- name    : MagicSquares.TypeP.linSq_hasPBlockProperty_v3
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:28:30.91698+00:00
-- url     : https://prove2.me/theorems/a4082e03-82ff-5dc6-8679-c986bf3273f7
-- title:
--   Corrected Lemma 4.3 — every cyclic block has the required sum
-- statement:
--   For every prime $p$ and every $r\ge2$, let $S$ be the square of order $n=p^r$ produced by the corrected v3 Lorch construction. Every cyclic block of $p$ consecutive rows and $p$ consecutive columns, at any pair of natural starting indices, has sum $p^2(n^2-1)/2$. In doubled natural-number form,
--
--   $$
--   2\sum_{a=0}^{p-1}\sum_{b=0}^{p-1}
--   S_{(i+a)\bmod n,\,(j+b)\bmod n}=p^2(n^2-1).
--   $$
--
--   This includes wrapped and non-aligned windows, not merely a partition into disjoint blocks. The statement is specific to the source-faithful `Def_LorchLinear_v3`. It asserts only the block property; naturalness, complementarity and pandiagonal magic belong to separate targets.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.3, pp. 8--9, https://arxiv.org/abs/1712.09600v1. Fresh immutable target for the corrected v3 construction; the corresponding v1 universal target was separately disproved by explicit block-sum counterexamples.

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem linSq_hasPBlockProperty_v3 (hr : 2 ≤ r) :
    HasPBlockProperty p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares
