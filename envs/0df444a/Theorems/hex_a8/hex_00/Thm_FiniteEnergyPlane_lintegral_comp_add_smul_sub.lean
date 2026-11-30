-- Prove2me | Theorems.hex_a8.hex_00.Thm_FiniteEnergyPlane_lintegral_comp_add_smul_sub
-- name    : FiniteEnergyPlane.lintegral_comp_add_smul_sub
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:23:46.563986+00:00
-- url     : https://prove2.me/theorems/a80026a7-e9b5-5f34-9068-de9d64ec1cee
-- title:
--   Lebesgue integrals on the plane under a homothety with ratio t scale by t^{-2}
-- statement:
--   Let $H:\mathbb{C}\to[0,\infty]$ be measurable, $x\in\mathbb{C}$ and $t>0$. With Lebesgue measure on $\mathbb{C}$,
--   $$\int_{\mathbb{C}}H\big(x+t(z-x)\big)\,dz=t^{-2}\int_{\mathbb{C}}H(z)\,dz .$$
--
--   Role: the change of variables for homotheties of the plane centred at a point, in the form used for Sobolev and potential estimates.
--
--   **Formalization Note** The integrals are lower Lebesgue integrals `∫⁻` against `volume` on `ℂ`, and $t^{-2}$ is `ENNReal.ofReal (t ^ 2)⁻¹`.
-- source:
--   Change of variables for homotheties of Lebesgue measure (standard; e.g. L. C. Evans, Partial Differential Equations, 2nd ed., AMS (2010), proof of Theorem 5.6.4)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- For measurable `H : ℂ → [0, ∞]`, `x ∈ ℂ` and `t > 0`,
`∫ H(x + t (z - x)) dz = t⁻² ∫ H(z) dz` (Lebesgue measure on `ℂ`). -/
theorem lintegral_comp_add_smul_sub (H : ℂ → ℝ≥0∞) (hH : Measurable H) (x : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ z, H (x + t • (z - x)) = ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ z, H z := by
  sorry

end FiniteEnergyPlane
