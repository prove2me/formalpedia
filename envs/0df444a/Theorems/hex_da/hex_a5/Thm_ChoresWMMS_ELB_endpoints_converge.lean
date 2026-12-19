-- Prove2me | Theorems.hex_da.hex_a5.Thm_ChoresWMMS_ELB_endpoints_converge
-- name    : ChoresWMMS.ELB.endpoints_converge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:31.290174+00:00
-- url     : https://prove2.me/theorems/daa557bd-cf2c-53a5-9ed8-0155e080caa8
-- title:
--   With $K=t^2$, both endpoints of the bracket (22) converge to $e$
-- statement:
--   Both endpoints of the bracket (22) for $\gamma(I_{t,K})$ converge to $e$ when $K=t^2$.
--
--   Let $g=1+1/t$ and $q=g^{t-3}$. Theorem 5.2 brackets the optimal WMMS factor of the instance $I_{t,K}$ by
--   $$
--   q\,\frac{K}{K+t-1}\;\le\;\gamma(I_{t,K})\;\le\;g^{t-1}.
--   $$
--   Taking $K=t^2$, both endpoints converge to Euler's number as $t\to\infty$:
--   $$
--   \Big(1+\frac1t\Big)^{t-3}\frac{t^2}{t^2+t-1}\;\longrightarrow\; e,\qquad \Big(1+\frac1t\Big)^{t-1}\;\longrightarrow\; e .
--   $$
--
--   This is the limit step that turns Theorem 5.2 into Theorem 5.1 (no universal WMMS factor below $e$), and it shows that the bracket (22) is asymptotically tight.
--
--   **Formalization Note** The limits are along $t\in\mathbb N$, with `Filter.atTop`; $g$ and $q$ are the definitions `ChoresWMMS.ELB.g` and `ChoresWMMS.ELB.q`, and $K=t^2$ is cast from $\mathbb N$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5, after Theorem 5.2 (eq. 22), p. 11: 'By taking K = t^2, both endpoints of Equation (22) converge to e: (1 + 1/t)^{t−3} t^2/(t^2 + t − 1) → e, (1 + 1/t)^{t−1} → e.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChoresWMMS.ELB

open Filter Topology

theorem endpoints_converge :
    Tendsto (fun t : ℕ => q t * (((t ^ 2 : ℕ) : ℝ) / (((t ^ 2 : ℕ) : ℝ) + t - 1))) atTop
        (𝓝 (Real.exp 1)) ∧
    Tendsto (fun t : ℕ => g t ^ (t - 1)) atTop (𝓝 (Real.exp 1)) := by sorry

end ChoresWMMS.ELB
