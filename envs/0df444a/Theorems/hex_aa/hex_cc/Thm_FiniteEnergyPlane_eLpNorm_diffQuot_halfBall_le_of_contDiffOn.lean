-- Prove2me | Theorems.hex_aa.hex_cc.Thm_FiniteEnergyPlane_eLpNorm_diffQuot_halfBall_le_of_contDiffOn
-- name    : FiniteEnergyPlane.eLpNorm_diffQuot_halfBall_le_of_contDiffOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T10:26:23.299281+00:00
-- url     : https://prove2.me/theorems/aacc4268-adab-5b75-b875-d09f12b06065
-- title:
--   L^q bound for horizontal difference quotients on an upper half-ball in terms of the horizontal partial derivative
-- statement:
--   Let $E$ be a finite-dimensional real vector space and write $H=\{z\in\mathbb C:\ \operatorname{Im}z>0\}$. Let $1\le q\le\infty$, $c\in\mathbb C$, $\rho\in\mathbb R$ and $h\in\mathbb R\setminus\{0\}$. If $u:\mathbb C\to E$ is of class $C^1$ on $B(c,\rho+|h|)\cap H$, then
--   $$\Big\|\frac{u(\cdot+h)-u}{h}\Big\|_{L^q(B(c,\rho)\cap H)}\le\|\partial_s u\|_{L^q(B(c,\rho+|h|)\cap H)},$$
--   where $\partial_s u=Du(\cdot)\,1$ is the partial derivative in the real direction.
--
--   Role: the half-ball counterpart of `JHolomorphic.eLpNorm_diffQuot_le` for tangential (real-direction) shifts; it controls tangential difference quotients near the boundary of the upper half-plane, as used in boundary regularity for elliptic equations on half-disks.
--
--   **Formalization Note** $H$ is `{z : ℂ | 0 < z.im}`; the shift is `z + h` with `h : ℝ` coerced to `ℂ`; the quotient is `h⁻¹ • (u (z + h) - u z)`; $\partial_s u$ is `fderiv ℝ u z 1`; norms are `eLpNorm … q (volume.restrict …)` with `q : ℝ≥0∞`, `1 ≤ q`. No integrability of $u$ or $Du$ is assumed (the right side may be $\infty$).
-- source:
--   D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Lemma 7.23

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Horizontal difference quotients on an upper half-ball. Write `H = {Im z > 0}`. Let `q ≥ 1`,
`c : ℂ`, `ρ : ℝ` and a real `h ≠ 0`. If `u : ℂ → E` is of class `C¹` on `B(c, ρ + |h|) ∩ H`, then
the `L^q(B(c, ρ) ∩ H)` norm of `z ↦ h⁻¹ (u(z + h) - u(z))` is at most the
`L^q(B(c, ρ + |h|) ∩ H)` norm of the partial derivative `∂ₛu = Du(·) 1`. -/
theorem eLpNorm_diffQuot_halfBall_le_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : ℝ≥0∞) (hq : 1 ≤ q) (u : ℂ → E) (c : ℂ)
    (ρ h : ℝ) (hh : h ≠ 0)
    (hu : ContDiffOn ℝ 1 u (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) :
    eLpNorm (fun z => h⁻¹ • (u (z + h) - u z)) q
        (volume.restrict (ball c ρ ∩ {z : ℂ | 0 < z.im})) ≤
      eLpNorm (fun z => fderiv ℝ u z 1) q
        (volume.restrict (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) := by
  sorry

end FiniteEnergyPlane
