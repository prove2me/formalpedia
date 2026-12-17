-- Prove2me | Theorems.hex_6b.hex_c8.Thm_ParetoTiers_corollary_2
-- name    : ParetoTiers.corollary_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:27.474741+00:00
-- url     : https://prove2.me/theorems/6bc85fcd-7ae0-5cb0-b941-a0210ef9e619
-- title:
--   Corollary 2 — when a three-tier distribution with middle tier Q0 is a strict Pareto improvement
-- statement:
--   Let $F\in\mathcal F$ be $F=\pi_L\delta_{Q_L}+(1-\pi_L-\pi_H)\delta_{Q_0}+\pi_H\delta_{Q_H}$ with $Q_L<Q_0<Q_H$, $\pi_L,\pi_H>0$, $\pi_L+\pi_H<1$, where $Q_0=\sup_{\mathcal F}E[Q]$. Then $F$ is a strict Pareto improvement over the equity benchmark if and only if
--   $$\frac{Q_H-Q_0}{Q_0-Q_L}>\frac{\pi_L}{\pi_H}\,\frac{G^{-1}(\pi_L)}{G^{-1}(1-\pi_H)}.$$
--
--   Differences from the source: none.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Corollary 2, p. 17

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

open MeasureTheory

/-- **Corollary 2** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Corollary 2, p. 17, PDF 18). A feasible three-tier distribution
`F = π_L δ_{Q_L} + (1 − π_L − π_H) δ_{Q0} + π_H δ_{Q_H}`, where `Q_L < Q0 < Q_H`, `π_L, π_H > 0` and
`π_L + π_H < 1`, yields a strict Pareto improvement over the equity benchmark if and only if
`(Q_H − Q0)/(Q0 − Q_L) > (π_L/π_H) · G⁻¹(π_L)/G⁻¹(1 − π_H)`.

**Formalization Note.** `Q0 = equityQ 𝓕`; `F ∈ 𝓕` is "feasible"; the mixture is the measure
`π_L • δ_{Q_L} + (1 − π_L − π_H) • δ_{Q0} + π_H • δ_{Q_H}` (coefficients through `ENNReal.ofReal`, all
positive here). `G⁻¹ = T.Ginv`; `G⁻¹(1 − π_H) > G⁻¹(π_L) ≥ r_ ≥ 0`, so the right-hand side is a genuine
quotient, and `Q0 − Q_L > 0`. Both directions of the equivalence are stated. -/
theorem corollary_2 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (hF : F ∈ 𝓕) (QL QH πL πH : ℝ)
    (hQL : QL < equityQ 𝓕) (hQH : equityQ 𝓕 < QH) (hπL : 0 < πL) (hπH : 0 < πH)
    (hπ : πL + πH < 1)
    (hFeq : F = ENNReal.ofReal πL • Measure.dirac QL
      + ENNReal.ofReal (1 - πL - πH) • Measure.dirac (equityQ 𝓕)
      + ENNReal.ofReal πH • Measure.dirac QH) :
    IsStrictParetoImprovement T 𝓕 F ↔
      πL / πH * (T.Ginv πL / T.Ginv (1 - πH)) < (QH - equityQ 𝓕) / (equityQ 𝓕 - QL) := by sorry

end ParetoTiers
