-- Prove2me | Theorems.hex_95.hex_20.Thm_ChoresWMMS_lp_round_two
-- name    : ChoresWMMS.lp_round_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:17.713414+00:00
-- url     : https://prove2.me/theorems/95206fa6-e731-5cbd-822d-3cfd3d4329d2
-- title:
--   Rounding the WMMS assignment LP loses a factor $2$
-- statement:
--   This is the rounding step in the proof of Theorem 2 (Appendix A.2), with item eligibility at the load threshold.
--
--   Let $N=\{1,\dots,n\}$ be agents and $M=\{e_1,\dots,e_m\}$ items, with nonnegative additive costs $v_i(e_j)$ and positive weights. Let $T_i$ be a threshold for each agent $i$, and let $x=(x_{ij})$ be a fractional allocation. Assume:
--
--   1. $x_{ij}\ge 0$ and $\sum_i x_{ij}=1$ for every item $e_j$;
--   2. $x_{ij}>0$ only if $v_i(e_j)\le T_i$ (agent $i$ is eligible for $e_j$);
--   3. $\sum_j v_i(e_j)\,x_{ij}\le T_i$ for every agent $i$.
--
--   Then there is an integral allocation $A$ with
--
--   $$
--   v_i(A_i)\le 2\,T_i\qquad\text{for every agent } i .
--   $$
--
--   With $T_i=\alpha\,\mathrm{WMMS}_i$ (or $\alpha(1+\delta)$ times a $(1+\delta)$-approximation of it), every $\alpha$-WMMS allocation is a feasible integral point, and the theorem turns a basic solution of the linear program into a $2\alpha$-WMMS allocation. This is the source of the factor $2\alpha$ in Theorem 2.
--
--   **Formalization Note.** Eligibility is stated as a support condition on $x$ rather than by restricting the variables. The thresholds are arbitrary reals; the load condition forces them to be nonnegative.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (Proof of Theorem 2), pp. 29-30: the LP and its rounding via Shmoys-Tardos [29]; eligibility threshold taken at the load threshold alpha*WMMS_i

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem lp_round_two {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (T : Fin n → ℝ) (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) (helig : ∀ i j, 0 < x i j → I.v i j ≤ T i)
    (hload : ∀ i, ∑ j, I.v i j * x i j ≤ T i) :
    ∃ A : Fin m → Fin n, ∀ i, I.cost i (bundle A i) ≤ 2 * T i := by sorry

end ChoresWMMS
