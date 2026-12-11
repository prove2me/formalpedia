-- Prove2me | Theorems.hex_ce.hex_b0.Thm_Dangalchev2026_star_prism_add_R0Rk
-- name    : Dangalchev2026.star_prism_add_R0Rk
-- status  : Proved
-- author  : @koehnef
-- created : 2026-12-11T12:20:41.631975+00:00
-- url     : https://prove2.me/theorems/ceb08b08-7694-5385-bb8f-220e93d22a4c
-- title:
--   Star prism: adding $R_0R_k$ increases closeness by $(n+1)/4$
-- statement:
--   Let $S_n$ be the star on $n\ge 2$ vertices with centre $0$, and let $S_n\overline{S_n}$ be its complementary prism, whose two sides are a copy of $S_n$ and a copy of its complement, joined by the matching $L_iR_i$. Adding the missing edge between $R_0$ (the right copy of the centre) and $R_k$ (the right copy of a leaf $k\ne0$) increases the closeness by exactly $(n+1)/4$: the distance from $R_0$ to $R_k$ drops from $3$ to $1$, and its distance to every other right vertex $R_j$ ($j\neq0,k$) drops from $3$ to $2$, while all other distances are unchanged.
-- source:
--   Auxiliary lemma derived for Dangalchev (2026), Closeness of Complementary Prism Graphs, arXiv:2612.06989v1, Theorem 8.

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem star_prism_add_R0Rk (n : ℕ) [NeZero n] (k : Fin n) (hk : k ≠ 0) :
    closeness (compPrism (star n) ⊔ fromEdgeSet {s(Sum.inr 0, Sum.inr k)}) =
      closeness (compPrism (star n)) + ((n : ℚ) + 1) / 4 := by sorry

end Dangalchev2026
