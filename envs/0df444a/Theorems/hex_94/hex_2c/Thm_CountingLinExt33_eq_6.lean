-- Prove2me | Theorems.hex_94.hex_2c.Thm_CountingLinExt33_eq_6
-- name    : CountingLinExt33.eq_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:25.810365+00:00
-- url     : https://prove2.me/theorems/942c9efd-05e3-40b1-b1a3-5234df505cbf
-- title:
--   (6) — a single pattern has at most $2^{k-s}(M_\infty+1)\prod_{u\in Y}(M_u+2)$ states
-- statement:
--   Let $B$ be a maximum antichain of $P$, $X=V\setminus B$, $k=|X|$, $s=|Y|$, and let $g$ be a compatible pattern with multiplicities $M_u$ ($u\in Y$) and $M_\infty$. The number of states $(I,q)$ of the deadline dynamic program of $g$ is at most
--   $$2^{k-s}\,(M_\infty+1)\prod_{u\in Y}(M_u+2).$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (6), p. 5

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq_6 (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : IsMaximumAntichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (dpStates P B g hg).card ≤
      2 ^ ((core B).card - (upperCore P B).card) * (patternMult B g none + 1) *
        ∏ u ∈ upperCore P B, (patternMult B g (some u) + 2) := by sorry

end CountingLinExt33
