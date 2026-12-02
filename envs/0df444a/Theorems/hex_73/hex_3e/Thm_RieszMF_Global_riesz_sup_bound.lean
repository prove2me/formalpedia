-- Prove2me | Theorems.hex_73.hex_3e.Thm_RieszMF_Global_riesz_sup_bound
-- name    : RieszMF.Global.riesz_sup_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:15:57.966084+00:00
-- url     : https://prove2.me/theorems/733e167c-21ba-5920-a9c1-22a1b15db16a
-- title:
--   (7.4): $\|\mathcal I_{d-s-1}\mu\|_{L^\infty}\le C\|\mu\|_{L^\infty}^{(s+1)/d}$
-- statement:
--   This is the bound (7.4) on the Riesz potential of order $d-s-1$ of the mean-field density.
--
--   Let $d\ge3$ and $0\le s<d-2$. For a function $f$ on $\mathbb R^d$ write
--   $$\mathcal I_{d-s-1}f(x)=|\nabla|^{s+1-d}f(x)=c_{d,d-s-1}\int_{\mathbb R^d}\frac{f(y)}{|x-y|^{s+1}}\,dy ,$$
--   where $c_{d,\alpha}=\Gamma(\tfrac{d-\alpha}{2})/(2^{\alpha}\pi^{d/2}\Gamma(\tfrac{\alpha}{2}))$ is the normalizing constant of the Riesz potential. There is a constant $C>0$, depending only on $d$ and $s$, such that for every probability density $\mu\in L^\infty(\mathbb R^d)$ (that is, $\mu\ge0$ a.e., $\int\mu=1$),
--   $$\big\|\mathcal I_{d-s-1}\mu\big\|_{L^\infty}\le C\,\|\mu\|_{L^\infty}^{\frac{s+1}{d}} .$$
--
--   This is the special case $p=\infty$ of the interpolation bound of Lemma 2.3 (Hölder near the singularity, $L^1$ away from it), combined with $\|\mu\|_{L^1}=1$. In the proof of Theorem 1.2 it controls the factor $\||\nabla|^{s+1-d}\mu^\kappa\|_{L^\infty}$ in the commutator estimate of Proposition 5.15, so that together with (7.2) the corresponding error term in (7.11) is bounded by $\|\mu^\kappa\|_{L^\infty}^{(3+2s)/d}$.
--
--   **Formalization Note** $\|\cdot\|_{L^\infty}$ is `supNorm`, the real number `(eLpNorm f ⊤ volume).toReal`; the Riesz potential is `RieszMF.Linear.rieszPot d (d - s - 1)`.
-- source:
--   Rosenzweig–Serfaty, Global-in-time mean-field convergence for singular Riesz-type diffusive flows, arXiv:2108.09878v1, p. 36, equation (7.4) (application of Lemma 2.3 with p = ∞)

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RieszMF.Global

/-- (7.4) (p. 36), by Lemma 2.3 with `p = ∞`: for `d ≥ 3` and `0 ≤ s < d - 2` there is `C > 0`
such that for every probability density `μ ∈ L^∞`,
`‖|∇|^{s+1-d} μ‖_{L^∞} = ‖𝓘_{d-s-1} μ‖_{L^∞} ≤ C ‖μ‖_{L^∞}^{(s+1)/d}`. -/
theorem riesz_sup_bound :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 ≤ s → s < (d : ℝ) - 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ μ : RieszMF.Linear.E d → ℝ, IsProbDensity μ →
      supNorm (RieszMF.Linear.rieszPot d ((d : ℝ) - s - 1) μ) ≤ C * supNorm μ ^ ((s + 1) / d) := by sorry

end RieszMF.Global
