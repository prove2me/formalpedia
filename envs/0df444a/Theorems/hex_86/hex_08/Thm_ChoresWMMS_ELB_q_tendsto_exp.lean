-- Prove2me | Theorems.hex_86.hex_08.Thm_ChoresWMMS_ELB_q_tendsto_exp
-- name    : ChoresWMMS.ELB.q_tendsto_exp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:58:32.858728+00:00
-- url     : https://prove2.me/theorems/8608ea33-0a22-5c07-b9c6-943b573c653c
-- title:
--   $(1+1/t)^{t-3}\to e$
-- statement:
--   For an integer $t$ let $g_t=1+\frac1t$ and $q_t=g_t^{\,t-3}$, the parameter of the lower-bound family $I_{t,K}$ of Nguyen, Elbassioni and Rothe (platform definition `ChoresWMMS_ELowerBound`). Then
--   $$
--   \lim_{t\to\infty} q_t=\lim_{t\to\infty}\Bigl(1+\frac1t\Bigr)^{t-3}=e .
--   $$
--
--   Combined with the bound $\beta\ge qK/(K+t-1)$ for every $\beta$-WMMS allocation of $I_{t,K}$, this shows that the lower bounds produced by the family approach $e$. So no universal WMMS approximation factor for chores below $e$ exists.
--
--   **Formalization Note** The parameter $t$ ranges over the natural numbers and the limit is taken along `atTop`. For $t<3$ the truncated subtraction makes $q_t$ a junk value, but it does not affect the limit.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.3, proof of Theorem 5.2: the limit (1+1/t)^(t-3) -> e, p. 14.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Filter Topology

namespace ChoresWMMS.ELB

theorem q_tendsto_exp :
    Tendsto (fun t : ℕ => q t) atTop (𝓝 (Real.exp 1)) := by sorry

end ChoresWMMS.ELB
