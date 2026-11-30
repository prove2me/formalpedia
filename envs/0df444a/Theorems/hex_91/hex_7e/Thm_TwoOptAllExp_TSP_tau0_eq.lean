-- Prove2me | Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
-- name    : TwoOptAllExp.TSP.tau0_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:36.101133+00:00
-- url     : https://prove2.me/theorems/917ed95b-8284-5bbc-b42a-0fb142244f78
-- title:
--   $\tau_0$ is the tour of the all-zero states
-- statement:
--   The initial tour is the tour of the all-zero states (§4.1 and §4.3, p. 17: "All states of $\tau_0$ are 0").
--
--   For $n\ge1$, the initial tour $\tau_0$ of $G_n$ — the union of the paths $(A'_0\to A_0, C_0\to C'_0, B_0\to B'_0)$ in $F_0$, $(A'_i\to A_i, X_i\to X'_i)$ and $(Y'_i\to Y_i, C_i\to C'_i, D_i\to D'_i, E_i, B_i\to B'_i)$ in $F_i$ for $i\in[n-1]$, and $(Y'_n\to Y_n, C_n, X_n\to X'_n)$ in $F_n$ — equals the edge set determined by the assignment in which every state is $0$.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.1 (initial tour, p. 14) and §4.3 (p. 17)

import Mathlib
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

/-- §4.1 and §4.3, p. 17: the initial tour is the edge set of the all-zero assignment. -/
theorem tau0_eq (n : ℕ) (hn : 1 ≤ n) : tau0 n = tourOf n (fun _ => 0) := by sorry

end TwoOptAllExp.TSP
