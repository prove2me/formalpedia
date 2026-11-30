-- Prove2me | Theorems.hex_7f.hex_99.Thm_FiniteEnergyPlane_eLpNorm_fderiv_le_of_lipschitzWith
-- name    : FiniteEnergyPlane.eLpNorm_fderiv_le_of_lipschitzWith
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:00:25.412176+00:00
-- url     : https://prove2.me/theorems/7f991766-1291-4cdd-9fe0-de938ddd74f1
-- title:
--   L^p bound for the derivative of a compactly supported Lipschitz map of the plane by its Cauchy-Riemann operator
-- statement:
--   Let $1<p<\infty$. There is a constant $C$ such that every Lipschitz map $f:\mathbb{C}\to\mathbb{C}$ with compact support satisfies
--   $$\|Df\|_{L^p(\mathbb{C})}\le C\,\|\partial_s f+i\,\partial_t f\|_{L^p(\mathbb{C})},$$
--   where $z=s+it$ and $Df$, $\partial_s f=Df\cdot 1$, $\partial_t f=Df\cdot i$ are the pointwise derivatives (which exist almost everywhere). The constant depends only on $p$, not on $f$ or its Lipschitz constant.
--
--   This extends the $L^p$ Cauchy-Riemann estimate from $C^1$ maps to Lipschitz maps, so it applies to maps that are only piecewise $C^1$, for instance maps glued along a curve.
--
--   **Formalization Note** $Df$ is `fderiv ℝ f z` (Mathlib's convention: `0` where `f` is not differentiable) and the left side is the $L^p$ norm of its operator norm. Lebesgue measure `volume` on `ℂ`, exponent `ENNReal.ofReal p`.
-- source:
--   Standard Calderon-Zygmund estimate; E. M. Stein, Singular Integrals and Differentiability Properties of Functions, Ch. III, Section 1.3

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory
open scoped NNReal ENNReal

/-- For `1 < p < ∞` there is `C` such that every Lipschitz `f : ℂ → ℂ` with compact support
satisfies `‖Df‖_{L^p(ℂ)} ≤ C ‖∂ₛf + i ∂ₜf‖_{L^p(ℂ)}`, with the pointwise derivative `Df`
(`0` where `f` is not differentiable). -/
theorem eLpNorm_fderiv_le_of_lipschitzWith (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f → HasCompactSupport f →
      eLpNorm (fun z => fderiv ℝ f z) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
          (ENNReal.ofReal p) volume := by
  sorry

end FiniteEnergyPlane
