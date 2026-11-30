-- Prove2me | Theorems.hex_9f.hex_63.Thm_CountingLinExt33_order_ideal_dp
-- name    : CountingLinExt33.order_ideal_dp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:15:41.197134+00:00
-- url     : https://prove2.me/theorems/9f639aa1-1aad-4ff7-ae21-7f90cdc5e3f2
-- title:
--   §3.1 — the order-ideal DP runs in $O^*(|\mathcal I(P)|)$ time and space
-- statement:
--   Given an $n$-element poset $P$, the number $e(P)$ of linear extensions can be computed deterministically in $O^*(|\mathcal I(P)|)$ time and space, where $\mathcal I(P)$ is the family of order ideals of $P$.
--
--   **Formalization Note** One program and constants $c,d$: on every valid encoding of $P$ it halts with $e(P)$ in register $0$ within logarithmic cost and space $c(n+1)^d\,|\mathcal I(P)|$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.1, pp. 2–3 ("computes $F(V)=e(P)$ in $O^*(|\mathcal I(P)|)$ time and space"), after [DMB06]

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem order_ideal_dp :
    CountsInStarTime (fun _ _ => True) (fun _ P => (idealCount P Finset.univ : ℝ)) := by sorry

end CountingLinExt33
