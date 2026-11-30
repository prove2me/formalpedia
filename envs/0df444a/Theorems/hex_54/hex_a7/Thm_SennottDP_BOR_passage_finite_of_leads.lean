-- Prove2me | Theorems.hex_54.hex_a7.Thm_SennottDP_BOR_passage_finite_of_leads
-- name    : SennottDP.BOR.passage_finite_of_leads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:38:46.221934+00:00
-- url     : https://prove2.me/theorems/54a7475d-f82a-4547-b961-513860184b9f
-- title:
--   Finite passage times inside a positive recurrent class
-- statement:
--   Let $d$ be a randomized stationary policy and consider the Markov chain it induces. Let $j$ be a positive recurrent state ($P_d(T_j<\infty\mid X_0=j)=1$ and $m_{jj}(d)<\infty$) and let $x\neq j$ be a state that $j$ leads to ($P_d(X_t=x\mid X_0=j)>0$ for some $t$). Then
--
--   1. $d\in\Re(j,x)$: starting from $j$ the state $x$ is reached with probability one and $m_{jx}(d)<\infty$;
--   2. if moreover $c_{jj}(d)<\infty$ and $E_d[C(X_n,A_n)\mid X_0=j]<\infty$ for every $n$, then $d\in\Re^*(j,x)$, i.e. also $c_{jx}(d)<\infty$.
--
--   This is the standard fact that within a positive recurrent class mean first passage times (and, with finite cycle costs, mean first passage costs) between states are finite (Sennott 1999, Appendix C.2, Proposition C.2.6, p. 301). It is used in the proof of Theorem 7.5.6 to reach the states of $D\cap R_d$ from $z$ in the verification of (SEN3).
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Appendix C.2, Proposition C.2.6, p. 301; used in the proof of Theorem 7.5.6, pp. 145-146

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- In the chain induced by a randomized stationary policy `d`, if `j` is positive recurrent and
`j` leads to `x ≠ j`, then `d ∈ ℜ(j,x)`; if moreover `c_{jj}(d) < ∞` and all expected costs
`E_d[C(X_n,A_n) | X_0 = j]` are finite, then `d ∈ ℜ*(j,x)`. -/
theorem passage_finite_of_leads {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) (j x : S) (hjx : x ≠ j) (hj : PosRecurrent d.toPolicy j)
    (hlead : LeadsTo d.toPolicy j x) :
    InR d.toPolicy j {x} ∧
      (passageCost d.toPolicy j {j} < ⊤ → (∀ n, expCost d.toPolicy j n ≠ ⊤) →
        passageCost d.toPolicy j {x} < ⊤) := by sorry

end SennottDP.BOR
