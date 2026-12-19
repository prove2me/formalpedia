-- Prove2me | Theorems.hex_6b.hex_64.Thm_FiniteEnergyPlane_exists_re_frame_fderiv_pos_of_expDecay
-- name    : FiniteEnergyPlane.exists_re_frame_fderiv_pos_of_expDecay
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:06:02.700759+00:00
-- url     : https://prove2.me/theorems/6b643b41-5a18-536c-9694-b09be8c32225
-- title:
--   Sign of the radial frame component of the derivative at a negative puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped and write $y=e^{2a(y)}\mathrm{proj}(y)$ for $y\neq0$, with $\mathrm{proj}(y)\in S$. Let $u$ be defined near $w\in\mathbb C$ with values in $\mathbb R^4$, differentiable (over $\mathbb R$) and nonzero for $z\ne w$ near $w$. Suppose that in the coordinates $z=w+e^{-2\pi(s+it)}$ the functions $a(u)+Ts-d$ and $\mathrm{proj}(u)-X(t)$ decay like $e^{-bs}$ in $C^\infty$, where $T,b>0$, $d\in\mathbb R$ and $X:\mathbb R\to\mathbb R^4$ is arbitrary. Let $\Psi_x:\mathbb R^4\to\mathbb C^2$, $x\in S$, be real-linear maps depending continuously on $x$, with first component of $\Psi_x(x)$ equal to $\tfrac12$. Then for all $z\ne w$ sufficiently close to $w$
--   $$\operatorname{Re}\Bigl(\Psi_{\mathrm{proj}(u(z))}\bigl(e^{-2a(u(z))}\,Du(z)(z-w)\bigr)\Bigr)_1>0.$$
--
--   Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: near a negative puncture the first frame component of the tangent direction of the curve has no zero and winds like $(z-w)^{-1}$. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $a(u)$ and $\mathrm{proj}(u)$ in the end coordinates are `endA`, `endW` with `cylEndAt w`. No holomorphy is assumed.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `u` be differentiable and nonzero on a punctured neighbourhood of `w ∈ ℂ`. In the coordinates
`z = w + e^{-2π(s+it)}` let `aCoord H (u) + Ts - d` and `proj H (u) - X(t)` decay like `e^{-bs}` in
`C^∞`, where `T, b > 0` and `X` is any function of `t`. Let `Ψ x : ℝ⁴ → ℂ²` be real-linear maps,
continuous in `x ∈ S = H⁻¹(1)`, with `(Ψ x x)₁ = 1/2`. Then
`Re (Ψ_{proj u(z)} (e^{-2a(u(z))} Du(z)(z - w)))₁ > 0` for all `z ≠ w` close to `w`. -/
theorem exists_re_frame_fderiv_pos_of_expDecay (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V 1) (w : ℂ) (r₁ : ℝ) (hr₁ : 0 < r₁)
    (hu : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → DifferentiableAt ℝ u z ∧ u z ≠ 0)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (X : ℝ → V 1)
    (hA : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + T * p.1 - d) b)
    (hW : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u (cylEndAt w) p - X p.2) b)
    (Ψ : V 1 → V 1 →L[ℝ] ℂ × ℂ) (hΨ : ContinuousOn Ψ (energySurface H))
    (hΨx : ∀ x ∈ energySurface H, (Ψ x x).1 = 1 / 2) :
    ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      0 < (Ψ (proj H (u z)) (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w))).1.re := by
  sorry

end FiniteEnergyPlane
