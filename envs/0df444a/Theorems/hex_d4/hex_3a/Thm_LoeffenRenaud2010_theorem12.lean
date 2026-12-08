-- Prove2me | Theorems.hex_d4.hex_3a.Thm_LoeffenRenaud2010_theorem12
-- name    : LoeffenRenaud2010.theorem12
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:05:52.585968+00:00
-- url     : https://prove2.me/theorems/d43ae6fe-af08-5cf2-a9a5-3ea23f7c0193
-- title:
--   Theorem 1.2: log-convex scale derivative from log-convex jump tail
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume the tail $T(x)=\nu((-\infty,-x))$ is log-convex on $(0,\infty)$, allowing the identically zero tail. For every $q\ge0$ and every $q$-scale function $W$, $W$ is continuously differentiable on $(0,\infty)$ and $W'$ is log-convex there. Log-convexity means either identically zero on the positive half-line or strictly positive with convex logarithm.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 5, 8–14.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.theorem12
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧
      LoeffenRenaud2010.LogConvex (deriv W) := by sorry
