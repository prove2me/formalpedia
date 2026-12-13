-- Prove2me | Theorems.hex_b3.hex_e5.Thm_MagicSquares_TypeP_linSq_hasComplementaryProperty_v3
-- name    : MagicSquares.TypeP.linSq_hasComplementaryProperty_v3
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:26:46.328544+00:00
-- url     : https://prove2.me/theorems/b3e5f5c4-2c90-513c-9cd0-3eb6156741ce
-- title:
--   Corrected Lemma 4.2 — the constructed square is complementary
-- statement:
--   For every prime $p$ and every $r\ge2$, the square of order $n=p^r$ produced by the corrected v3 Lorch matrix has the complementary property. Starting at any pair of natural indices, take the $p$ entries at mutual distance $n/p=p^{r-1}$ along a broken main diagonal, reducing coordinates modulo $n$. Their sum is $p(n^2-1)/2$, expressed without division as
--
--   $$
--   2\sum_{k=0}^{p-1}S_{i+k(n/p),\,j+k(n/p)}=p(n^2-1).
--   $$
--
--   The indices in this display are read modulo $n$. This target concerns only `Def_LorchLinear_v3`, including the empty correction sums at $r=2$. It asserts complementarity alone; nonsingularity/naturalness and the separate $p\times p$ block property are proved as distinct targets.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.2, p. 8, https://arxiv.org/abs/1712.09600v1. Fresh immutable statement using the source-faithful corrected v3 construction; the corresponding v1 universal target was separately disproved by an order-eight counterexample.

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem linSq_hasComplementaryProperty_v3 (hr : 2 ≤ r) :
    HasComplementaryProperty p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares
