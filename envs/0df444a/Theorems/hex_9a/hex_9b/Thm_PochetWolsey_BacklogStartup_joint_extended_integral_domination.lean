-- Prove2me | Theorems.hex_9a.hex_9b.Thm_PochetWolsey_BacklogStartup_joint_extended_integral_domination
-- name    : PochetWolsey.BacklogStartup.joint_extended_integral_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:40.452989+00:00
-- url     : https://prove2.me/theorems/9a9ba697-15fc-48e9-b14b-826e636d2b7c
-- title:
--   Joint extended formulation is dominated by finitely many integral plans
-- statement:
--   **Domination of the joint extended formulation by finitely many integral plans.**
--
--   Fix a horizon $n$, a binary initial setup state $y_0\in\{0,1\}$, nonnegative demands $d_1,\dots,d_n$, and $M\ge\sum_{t=1}^n d_t$. Let $X(y_0,d,M)$ be the original mixed-integer feasible set of the joint backlogging/start-up model and $Q(y_0,d)$ its displayed extended formulation (Section 10.6), with transformed objective
--   $$C(s,r,y,z)=\sum_{t=0}^n h_ts_t+\sum_{t=1}^n\big(b_tr_t+q_ty_t+g_tz_t\big).$$
--
--   **Statement.** There is a finite nonempty set $F\subseteq X(y_0,d,M)$ of integral production plans, depending only on $(y_0,d,M)$, such that for every Wagner–Whitin cost vector ($h_t\ge0$, $b_t\ge0$, $q_t,g_t$ arbitrary reals) and every point $v\in Q(y_0,d)$ there is a plan $p\in F$ with
--   $$C(p)\ \le\ C(v).$$
--
--   This is the integrality half of Theorem 10.22: together with the validity of $Q$ for $X$, it shows that the linear program over $Q$ attains the same optimal value as the mixed-integer program and that both optima are attained.
--
--   **Formalization Note** $C(v)$ is evaluated at the point coordinates of the lift $v$; the fraction coordinates $\alpha,\beta$ do not enter the objective.
-- source:
--   Pochet & Wolsey, Production Planning by Mixed Integer Programming, Springer 2006, https://doi.org/10.1007/0-387-33477-7, Chapter 10, Section 10.6, pp. 330-331 (original formulation of WW-U-B,SC and its displayed extended formulation; ingredient of Theorem 10.22)

import Mathlib
import Definitions.hex_82.hex_4d.Def_PochetWolsey_BacklogStartup_JointModel

namespace PochetWolsey.BacklogStartup

theorem joint_extended_integral_domination {n : ℕ} (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1)
    (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (M : ℝ) (hM : demandSum d 1 n ≤ M) :
    ∃ F : Set (JointPoint n), F.Finite ∧ F.Nonempty ∧ F ⊆ JointFeasible y0 d M ∧
      ∀ c : JointCosts n, c.WagnerWhitin → ∀ v ∈ JointExtended y0 d,
        ∃ p ∈ F, jointCost c p ≤ jointCost c v.point := by sorry

end PochetWolsey.BacklogStartup
