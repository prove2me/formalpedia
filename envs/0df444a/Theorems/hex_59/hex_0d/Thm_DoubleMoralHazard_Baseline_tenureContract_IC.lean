-- Prove2me | Theorems.hex_59.hex_0d.Thm_DoubleMoralHazard_Baseline_tenureContract_IC
-- name    : DoubleMoralHazard.Baseline.tenureContract_IC
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:45.380274+00:00
-- url     : https://prove2.me/theorems/590d3959-611e-5428-8159-acaa1eadd9a1
-- title:
--   Incentive compatibility of tenure-and-termination contracts
-- statement:
--   Let $\gamma = \gamma(w;\bar w, j^u, j^o)$ be the tenure-and-termination contract with tenure threshold $\bar w$, jumps $j^u$ at reported $u$-arrivals and $j^o$ at $o$-arrivals, and initial promised utility $w$: drift $dW_t = r(W_t-\bar w)\,dt$ between events, jump to $\min\{W_{t-}+j,\bar w\}$ with the excess paid out, termination when $W$ reaches $0$. Assume
--
--   1. $0\le w\le\bar w$;
--   2. (IC-truthful) $j^u\ge R^u$, and $j^o\ge 0$;
--   3. (promise keeping at the tenure threshold) $r\bar w=\mu\,(p\,j^u+(1-p)\,j^o)$;
--   4. (IC-effort) $c\le\mu\,(p\,j^u+(1-p)\,j^o)$, i.e. $p\,j^u+(1-p)\,j^o\ge\beta$.
--
--   Then $\gamma$ is incentive compatible: for every measurable effort-and-reporting strategy $\sigma$ of the agent,
--   $$u(\gamma,\sigma)\le u(\gamma,\bar\nu,N^u),$$
--   so full effort with truthful reporting is optimal for the agent.
--
--   The contracts $\gamma^1(w),\gamma^2(w),\gamma^3(w)$ of Definitions 1–3 are the cases $(\bar w,j^u,j^o)=(\bar w^1,R^u,0)$, $(\bar w^2,R^u,\beta^o)$, $(\bar w^3,\beta,\beta)$, which satisfy these hypotheses in their respective scenarios. This is the (IC) part of the membership $\gamma^i(w^i)\in\Gamma^{IC}$ asserted in Theorem 1.
-- source:
--   Tian, Astashkina and Duenyas, Dynamic Contract Design in the Presence of Double Moral Hazard, SSRN 4249177 (preprint), p. 21, Theorem 1 (membership γⁱ(wⁱ) ∈ Γ^IC), with Definitions 1–3, pp. 15–17, and the contract space Γ, limited liability and (IC), pp. 11–12

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts

namespace DoubleMoralHazard.Baseline
theorem tenureContract_IC (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo)
    (hpk : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hc : P.c ≤ P.mu * (P.p * ju + (1 - P.p) * jo)) :
    IsIC P (tenureContract P wbar ju jo w) := by sorry
end DoubleMoralHazard.Baseline
