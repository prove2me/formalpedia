-- Prove2me | Theorems.hex_5b.hex_09.Thm_IdentityTesting39_ExactRadius_poi_eq11_hellinger_le_triangular
-- name    : IdentityTesting39.ExactRadius.poi_eq11_hellinger_le_triangular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:06.743991+00:00
-- url     : https://prove2.me/theorems/5b09572f-82be-5de0-b2f9-196a02abffaa
-- title:
--   Squared Hellinger distance is bounded by the triangular mean cost
-- statement:
--   Let $\iota$ be a finite index set and let $r=(r_i)$ and $q=(q_i)$ be nonnegative vectors. With the triangular cost $T_q(r)=(r-q)^2/(r+q)$ (value zero when $r=q=0$),
--
--   $$\sum_i\bigl(\sqrt{r_i}-\sqrt{q_i}\bigr)^2\le\sum_i T_{q_i}(r_i).$$
--
--   This compares the product Poisson law at intensities $nr$ with the null law at intensities $nq$ through the mean objective of the moment program.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §5, display (11), printed p.7 / PDF p.8

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §5, display (11), printed p.7 / PDF p.8. -/
theorem poi_eq11_hellinger_le_triangular (ι : Type) [Fintype ι] (r q : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, (Real.sqrt (r i)-Real.sqrt (q i))^2) ≤ ∑ i, triangularCost (q i) (r i) := by sorry

end IdentityTesting39.ExactRadius
