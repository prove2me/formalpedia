-- Prove2me | Theorems.hex_72.hex_f0.Thm_PriorAgnosticAgg_avgCert_large
-- name    : PriorAgnosticAgg.avgCert_large
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:35.722068+00:00
-- url     : https://prove2.me/theorems/72f0ff68-49e9-54d8-a7c0-2c3b2b06d4e5
-- title:
--   Simple averaging: certificate for priors $1/5\le\lambda\le1/2$
-- statement:
--   **Certificate for simple averaging at priors $\tfrac15\le\lambda\le\tfrac12$.** For every such prior, the coefficients
--   $$\alpha=\frac{1-2\lambda}4,\qquad\gamma=\frac{1-3\lambda}{4\lambda}$$
--   satisfy the three certificate conditions $\mathrm{avgCert}(\lambda,\alpha,\gamma)$ ([definition](p2m:definition/8fa4fbf9-1933-5b58-8d0d-ea7e0f8d80e4)). At $\lambda=\tfrac12$ the certificate is $R(x,y)=\tfrac{1-4xy}{16}$, the uniform-prior certificate. The conditions are tight there, at one perfectly informed and one uninformed expert.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib
import Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert

namespace PriorAgnosticAgg
theorem avgCert_large (l : ℝ) (hl0 : 1/5 ≤ l) (hl1 : l ≤ 1/2) :
    avgCert l ((1 - 2*l)/4) ((1 - 3*l)/(4*l)) := by sorry
end PriorAgnosticAgg
