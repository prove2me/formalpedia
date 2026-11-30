-- Prove2me | Theorems.hex_4f.hex_81.Thm_JHolomorphic_eLpNorm_le_of_eq_clm_comp_conj
-- name    : JHolomorphic.eLpNorm_le_of_eq_clm_comp_conj
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T16:07:48.808693+00:00
-- url     : https://prove2.me/theorems/4f817f5a-be15-5217-be8c-09f37be5403e
-- title:
--   L^p bound for a function extended across the real axis by a linear reflection
-- statement:
--   Let $E$ be a real normed space, $1\le p\le\infty$, $A:E\to E$ a continuous linear map, and $\mathbb H=\{\operatorname{Im}z>0\}$. Let $f,g:\mathbb C\to E$, with $f$ almost everywhere strongly measurable on $\mathbb C$ and $g$ almost everywhere strongly measurable on $\mathbb H$. If $f=g$ on $\mathbb H$ and $f(z)=A\,g(\bar z)$ whenever $\operatorname{Im}z<0$, then
--   $$\|f\|_{L^p(\mathbb C)}\le(1+\|A\|)\,\|g\|_{L^p(\mathbb H)}.$$
--
--   Role: controls the $L^p$ norm of a function obtained by extending a half-plane function to the whole plane through a linear reflection across the real axis.
--
--   **Formalization Note** Norms are `eLpNorm … p` with `p : ℝ≥0∞`, for Lebesgue measure on `ℂ` and its restriction to `{z | 0 < z.im}`; `‖A‖ₑ` is the extended operator norm and $\bar z$ is `starRingEnd ℂ z`. Nothing is assumed on the real axis.
-- source:
--   Standard measure theory (reflection across the boundary of the half-plane)

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open MeasureTheory
open scoped ENNReal

/-- Let `1 ≤ p ≤ ∞`, let `A : E → E` be a continuous linear map and let `f, g : ℂ → E` with `f`
a.e. strongly measurable and `g` a.e. strongly measurable on the upper half-plane
`H = {Im z > 0}`. If `f = g` on `H` and `f(z) = A (g (z̄))` for `Im z < 0`, then
`‖f‖_{L^p(ℂ)} ≤ (1 + ‖A‖) ‖g‖_{L^p(H)}`. -/
theorem eLpNorm_le_of_eq_clm_comp_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (A : E →L[ℝ] E) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g (volume.restrict {z : ℂ | 0 < z.im}))
    (h₁ : ∀ z : ℂ, 0 < z.im → f z = g z)
    (h₂ : ∀ z : ℂ, z.im < 0 → f z = A (g ((starRingEnd ℂ) z))) :
    eLpNorm f p volume ≤ (1 + ‖A‖ₑ) * eLpNorm g p (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end JHolomorphic
