-- Prove2me | Theorems.hex_97.hex_cb.Thm_SennottDP_BOR_sen_of_bor
-- name    : SennottDP.BOR.sen_of_bor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:38:45.707969+00:00
-- url     : https://prove2.me/theorems/97cbf492-d41c-50bb-91f1-6481e48441e5
-- title:
--   (BOR) implies (SEN)
-- statement:
--   Assume the (BOR) assumptions of Sennott (1999), Theorem 7.5.6, p. 145, for a distinguished state $z$, a randomized stationary policy $d$ and $\varepsilon$:
--
--   1. (BOR1) $d$ is $z$ standard, with positive recurrent class $R_d$;
--   2. (BOR2) $\varepsilon>0$ and $D=\{i : C(i,a)\le J_d+\varepsilon \text{ for some } a\}$ is finite;
--   3. (BOR3) every $i\in D-R_d$ can be reached from $z$ by a policy $\theta_i\in\Re^*(z,i)$.
--
--   Then the (SEN) assumptions hold for $z$: there are a finite function $M\ge0$ and a constant $L\ge0$ with
--   $$\sup_{\alpha\in(0,1)}(1-\alpha)V_\alpha(z)<\infty,\qquad -L\le h_\alpha(i)\le M(i)\quad(i\in S,\ \alpha\in(0,1)),$$
--   where $h_\alpha(i)=V_\alpha(i)-V_\alpha(z)$.
--
--   This is the first assertion of Theorem 7.5.6(i); (SEN1–2) come from the $z$ standard policy (Proposition 7.5.3) and the content is the lower bound (SEN3).
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Theorem 7.5.6(i), p. 145 (first assertion), proof pp. 145-146

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- Sennott (1999), Theorem 7.5.6, p. 145, first assertion of (i): under the (BOR) assumptions
for `z`, `d` and `ε`, the (SEN) assumptions hold for `z`. -/
theorem sen_of_bor {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act) (z : S)
    (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ Mf : S → ℝ, ∃ L : ℝ, SENWith M z Mf L := by sorry

end SennottDP.BOR
