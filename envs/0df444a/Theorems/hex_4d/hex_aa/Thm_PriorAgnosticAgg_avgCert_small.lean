-- Prove2me | Theorems.hex_4d.hex_aa.Thm_PriorAgnosticAgg_avgCert_small
-- name    : PriorAgnosticAgg.avgCert_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:36.430604+00:00
-- url     : https://prove2.me/theorems/4daa8389-91b4-5f80-9c5b-692b025c120c
-- title:
--   Simple averaging: certificate for priors $\lambda\le1/5$
-- statement:
--   **Small-prior certificate for simple averaging.** For every prior $0<\lambda\le\tfrac15$, the coefficients
--   $$\alpha=\frac{11+17\lambda}{500\lambda},\qquad\gamma=\frac{39+198\lambda-1300\lambda^2}{2000\lambda^2}$$
--   satisfy the three certificate conditions $\mathrm{avgCert}(\lambda,\alpha,\gamma)$ ([definition](p2m:definition/8fa4fbf9-1933-5b58-8d0d-ea7e0f8d80e4)).
--
--   With [the concavity reduction](p2m:theorem/32a0cbe6-68ae-5c10-a327-ba7f9f67e2e1), this proves the per-profile bound for simple averaging at small priors. Summed over the four signal profiles, the bound gives regret at most $(\theta_2-\theta_1)^2/16$.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib
import Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert

namespace PriorAgnosticAgg
theorem avgCert_small (l : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/5) :
    avgCert l ((11 + 17*l)/(500*l)) ((39 + 198*l - 1300*l^2)/(2000*l^2)) := by sorry
end PriorAgnosticAgg
