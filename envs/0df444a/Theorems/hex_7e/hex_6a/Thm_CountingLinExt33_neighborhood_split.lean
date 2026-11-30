-- Prove2me | Theorems.hex_7e.hex_6a.Thm_CountingLinExt33_neighborhood_split
-- name    : CountingLinExt33.neighborhood_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:25:12.896144+00:00
-- url     : https://prove2.me/theorems/7e6ab3fe-0806-569c-a157-096d18c33134
-- title:
--   §5 — $D_v,S_v\subseteq R$ and $R=\Lambda\sqcup Y$ for $R=N_{G(P)}(B)$
-- statement:
--   Let $B$ be an antichain of $P$ and $R=N_{G(P)}(B)$ its neighborhood in the comparability graph. Then $D_v,S_v\subseteq R$ for all $v\in B$, and $R=\Lambda\sqcup Y$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §5, p. 9

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem neighborhood_split (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ v ∈ B, predecessors P B v ⊆ graphNeighbors (comparability P) B ∧
      successors P B v ⊆ graphNeighbors (comparability P) B) ∧
    lowerCore P B ∪ upperCore P B = graphNeighbors (comparability P) B ∧
    Disjoint (lowerCore P B) (upperCore P B) := by sorry

end CountingLinExt33
