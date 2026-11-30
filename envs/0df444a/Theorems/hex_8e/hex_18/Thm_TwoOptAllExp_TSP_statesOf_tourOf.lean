-- Prove2me | Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
-- name    : TwoOptAllExp.TSP.statesOf_tourOf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:23.418589+00:00
-- url     : https://prove2.me/theorems/8e18f6d0-dfed-5263-b52f-b7ef0bc5199c
-- title:
--   The states of the edge set determined by an assignment are that assignment
-- statement:
--   The states of the edge set determined by an assignment are that assignment (§4.3, p. 17).
--
--   Let $n\ge1$ and let $s$ be any assignment of states for $G_n$. Form the edge set $T(s)$ determined by $s$: the fixed edges at the degree-two vertices, the pairing of $F_0$ selected by $C_0$, the pairings of the upper and lower gadgets of $F_i$ given by $D_i$ and $E_i$ (Figs. 5 and 6) with the interface endpoints selected by the states $A_{i-1},A_i,B_{i-1},B_i$, and the two edges at $C_n$. Then the states of $T(s)$ in the sense of Definition 10 are exactly $s$:
--   $$\mathrm{st}(T(s)) = s.$$
--   No validity condition is needed: Definition 10 reads off each state from edges that $T(s)$ contains by construction.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.3, Definition 10, p. 17

import Mathlib
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

/-- §4.3, p. 17: the states of the edge set determined by any assignment are that assignment. -/
theorem statesOf_tourOf (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s) :
    statesOf n (tourOf n s) = s := by sorry

end TwoOptAllExp.TSP
