-- Prove2me | Theorems.hex_7e.hex_3d.Thm_ParetoTiers_equation_1
-- name    : ParetoTiers.equation_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:16.550897+00:00
-- url     : https://prove2.me/theorems/7e3d3fc6-d9f4-5ec5-a075-9d98b401f37e
-- title:
--   Equation (1) — utility gain = average-quality effect + Stieltjes sorting gains
-- statement:
--   Let $G$ be a type distribution and $\mathcal F$ a feasible set with the standing assumptions, $Q_0=\sup_{F\in\mathcal F}E_F[Q]$. For every $F\in\mathcal F$ with implementing mechanism $(Q,p)$ and every $r\in[\underline r,\bar r]$,
--   $$rQ(r)-p(r)-rQ_0=r\big[E_F[Q]-Q_0\big]+\int_{\underline r}^{r}(r-s)\,G(s)\,dQ(s)+\int_{r}^{\bar r}(s-r)\,[1-G(s)]\,dQ(s),$$
--   where $dQ$ is the Stieltjes measure induced by the nondecreasing allocation rule $Q$.
--
--   Differences from the source:
--   - encoding: ∫_{r_}^{r} … dQ(s) and ∫_{r}^{r̄} … dQ(s), dQ the Stieltjes measure of the nondecreasing Q → Bochner integrals over Icc lo r and Icc r hi against the Lebesgue–Stieltjes measure of the right-continuous modification of s ↦ F⁻¹(G(s)) (constant outside [r_, r̄]); reason: the integrands vanish at s = r, s = r_ (G(r_) = 0) and s = r̄ (G(r̄) = 1), so endpoint conventions and atoms there contribute nothing; the modification changes Q only at countably many points, which do not change the Stieltjes measure
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Equation (1), Section 3.2, p. 13

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

open MeasureTheory

/-- **Equation (1)** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Equation (1), Section 3.2, p. 13, PDF 14). For any feasible distribution `F`
and its implementing mechanism `(Q, p)`, every type `r ∈ [r_, r̄]` has
`rQ(r) − p(r) − rQ0 = r[E_F[Q] − Q0] + ∫_{r_}^{r} (r − s) G(s) dQ(s) + ∫_{r}^{r̄} (s − r)[1 − G(s)] dQ(s)`,
where `dQ` is the Stieltjes measure induced by the nondecreasing allocation rule `Q`.

**Formalization Note.** `rQ(r) − p(r)` is `utility T F r` (envelope formula with the budget-balancing
constant); `Q0 = equityQ 𝓕`; `dQ = sortingMeasure T F`, the Lebesgue–Stieltjes measure of the
right-continuous modification of `Q = F⁻¹ ∘ G` (constant outside `[r_, r̄]`). The Stieltjes integrals
are taken over the closed intervals `[r_, r]` and `[r, r̄]`; the integrands vanish at `s = r`, at
`s = r_` (`G(r_) = 0`) and at `s = r̄` (`G(r̄) = 1`), so atoms of `dQ` at these points contribute
nothing and the choice of open or closed endpoints is immaterial. `𝓕` carries the standing
assumptions of Sections 2.2–2.3 (`IsFeasibleSet`). -/
theorem equation_1 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (hF : F ∈ 𝓕) (r : ℝ) (hr : r ∈ Set.Icc T.lo T.hi) :
    utility T F r - r * equityQ 𝓕 =
      r * (mean F - equityQ 𝓕)
        + ∫ s in Set.Icc T.lo r, (r - s) * T.G s ∂(sortingMeasure T F)
        + ∫ s in Set.Icc r T.hi, (s - r) * (1 - T.G s) ∂(sortingMeasure T F) := by sorry

end ParetoTiers
