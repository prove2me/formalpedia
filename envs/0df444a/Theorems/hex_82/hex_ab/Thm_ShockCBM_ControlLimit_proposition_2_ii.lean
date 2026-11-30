-- Prove2me | Theorems.hex_82.hex_ab.Thm_ShockCBM_ControlLimit_proposition_2_ii
-- name    : ShockCBM.ControlLimit.proposition_2_ii
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-10-22T07:17:34.157329+00:00
-- url     : https://prove2.me/theorems/82ab5ed6-b33c-462b-bd71-c70a420116eb
-- title:
--   Proposition 2(ii), p. 14 — the next-period damage Z(s) is stochastically increasing in the degradation level x
-- statement:
--   Consider the shock degradation model under its standing assumptions, and for a state $s=(x,n,t)$ let $Z(s)$ be the next period's damage under the predictive law at the state's hyperparameters $(\alpha_0+n,\beta_0+t,a_0+x,b_0+n)$. Then $Z(s)$ is stochastically increasing in $x$ in the usual stochastic order: for all $n,t\in\mathbb N$, all $x\le x'$ and every threshold $m\in\mathbb N$,
--   $$\mathbb P\big[Z(x,n,t)\ge m\big]\le\mathbb P\big[Z(x',n,t)\ge m\big].$$
--
--   When more damage has accumulated after the same number of shocks, more damage is expected in the next period.
--
--   **Formalization Note** As in part (i), the usual stochastic order is stated through tail sums at integer thresholds, equivalent to the paper's Definition 1 for $\mathbb N$-valued variables.
-- source:
--   Drent, Drent, Arts, Kapodistria, Real-Time Integrated Learning and Decision Making for Cumulative Shock Degradation, Manufacturing & Service Operations Management 25(1) (2023), doi:10.1287/msom.2022.1149, accepted manuscript, p. 14, Proposition 2(ii) (Definition 1, p. 31, (17))

import Mathlib
import Definitions.hex_95.hex_db.Def_ShockCBM_ControlLimit_NEF
import Definitions.hex_38.hex_de.Def_ShockCBM_ControlLimit_Setting

namespace ShockCBM.ControlLimit

theorem proposition_2_ii (M : Model) (hM : M.Standing) (x x' n t : ℕ) (hxx : x ≤ x') (m : ℕ) :
    M.tailZ (x, n, t) m ≤ M.tailZ (x', n, t) m := by sorry

end ShockCBM.ControlLimit
