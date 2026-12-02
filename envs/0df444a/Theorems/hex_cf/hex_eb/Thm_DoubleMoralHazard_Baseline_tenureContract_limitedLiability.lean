-- Prove2me | Theorems.hex_cf.hex_eb.Thm_DoubleMoralHazard_Baseline_tenureContract_limitedLiability
-- name    : DoubleMoralHazard.Baseline.tenureContract_limitedLiability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:50:05.742722+00:00
-- url     : https://prove2.me/theorems/cfeb2da8-c6c6-5852-adbd-50763d22ea95
-- title:
--   Tenure-and-termination contracts satisfy limited liability
-- statement:
--   Let $\gamma = \gamma(w;\bar w, j^u, j^o)$ be the tenure-and-termination contract with tenure threshold $\bar w$, promised-utility jump $j^u$ at each reported $u$-arrival, jump $j^o$ at each $o$-arrival and initial promised utility $W_{0-}=w$. Between observed events the promised utility follows $dW_t = r(W_t-\bar w)\,dt$; at an observed event at time $t$ it moves to $\min\{W_{t-}+j,\bar w\}$ and the agent is paid the excess $(W_{t-}+j-\bar w)^+$. Then $\gamma$ satisfies limited liability:
--
--   1. for every observed history $h$, the cumulative payment $t\mapsto L_t(h)$ is nondecreasing;
--   2. $L_t = 0$ for $t<0$ before any event;
--   3. an observed event at time $t$ never lowers the cumulative payment below its left limit: $L_{t-}(h) \le L_t(h\cdot e)$.
--
--   In the notation of the paper this is the requirement $I_t\ge 0$, $\ell_t\ge 0$ of the contract space $\Gamma$ (p. 11), specialized to the contracts $\gamma^1,\gamma^2,\gamma^3$ of Definitions 1–3, which are the cases $(\bar w,j^u,j^o)=(\bar w^1,R^u,0)$, $(\bar w^2,R^u,\beta^o)$, $(\bar w^3,\beta,\beta)$.
--
--   **Formalization Note.** The statement holds for arbitrary real parameters; no sign condition on the jumps is needed because each payment is a positive part.
-- source:
--   Tian, Astashkina and Duenyas, Dynamic Contract Design in the Presence of Double Moral Hazard, SSRN 4249177 (preprint), p. 21, Theorem 1 (membership γⁱ(wⁱ) ∈ Γ^IC), with Definitions 1–3, pp. 15–17, and the contract space Γ, limited liability and (IC), pp. 11–12

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts

namespace DoubleMoralHazard.Baseline
theorem tenureContract_limitedLiability (P : Params) (wbar ju jo w : ℝ) :
    IsLimitedLiability (tenureContract P wbar ju jo w) := by sorry
end DoubleMoralHazard.Baseline
