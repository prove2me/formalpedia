-- Prove2me | Theorems.hex_b6.hex_9f.Thm_FiniteEnergyPlane_setIntegral_halfAnnulus_eq_integral_circleMap
-- name    : FiniteEnergyPlane.setIntegral_halfAnnulus_eq_integral_circleMap
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:58:32.074347+00:00
-- url     : https://prove2.me/theorems/b69f5dd8-2e1c-50bc-90e7-37cb9ad024ce
-- title:
--   Integral over an upper half-annulus in polar coordinates
-- statement:
--   Let $F$ be a real Banach space, $0<a\le b$, and let $f:\mathbb C\to F$ be continuous on the closed half-annulus $\{a\le|z|\le b,\ \operatorname{Im}z\ge0\}$. Then
--   $$\int_{\{a\le|z|<b,\ \operatorname{Im}z>0\}}f(z)\,dz=\int_a^b r\int_0^\pi f(re^{i\theta})\,d\theta\,dr .$$
--
--   Role: converts area integrals over half-annuli into iterated integrals over semicircles, as used for energies of maps on half-disks.
--
--   **Formalization Note** The left side is a Bochner set integral for Lebesgue measure on $\mathbb C$; $re^{i\theta}$ is `circleMap 0 r θ` and the inner integral is the interval integral `∫ θ in 0..π`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32 (auxiliary statement)

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

/-- Integral over an upper half-annulus in polar coordinates. Let `0 < a ≤ b` and let `f : ℂ → F`
be continuous on the closed half-annulus `{a ≤ |z| ≤ b, Im z ≥ 0}`. Then
`∫_{a ≤ |z| < b, Im z > 0} f = ∫_a^b r ∫_0^π f(r e^{iθ}) dθ dr`. -/
theorem setIntegral_halfAnnulus_eq_integral_circleMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) :
    ∫ z in {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im}, f z =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap 0 r θ) := by
  sorry

end FiniteEnergyPlane
