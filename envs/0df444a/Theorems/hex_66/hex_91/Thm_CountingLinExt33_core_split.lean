-- Prove2me | Theorems.hex_66.hex_91.Thm_CountingLinExt33_core_split
-- name    : CountingLinExt33.core_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:18:15.828949+00:00
-- url     : https://prove2.me/theorems/6691c765-ecfb-4992-b21d-c0e5be79ebe6
-- title:
--   §3.2 — for a maximum antichain the core is $X=\Lambda\sqcup Y$
-- statement:
--   Let $B$ be a maximum antichain of $P$, $X=V\setminus B$, $D_v=\{x\in X:x<_Pv\}$, $S_v=\{x\in X:v<_Px\}$, $\Lambda=\bigcup_{v\in B}D_v$ and $Y=\bigcup_{v\in B}S_v$. Then every $x\in X$ is comparable to some element of $B$, so $X=\Lambda\cup Y$, and $\Lambda\cap Y=\varnothing$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.2, p. 3

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem core_split (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : IsMaximumAntichain P B) :
    lowerCore P B ∪ upperCore P B = core B ∧ Disjoint (lowerCore P B) (upperCore P B) := by sorry

end CountingLinExt33
