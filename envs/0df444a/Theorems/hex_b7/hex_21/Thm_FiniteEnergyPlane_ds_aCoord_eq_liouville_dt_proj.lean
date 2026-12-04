-- Prove2me | Theorems.hex_b7.hex_21.Thm_FiniteEnergyPlane_ds_aCoord_eq_liouville_dt_proj
-- name    : FiniteEnergyPlane.ds_aCoord_eq_liouville_dt_proj
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T17:41:06.127098+00:00
-- url     : https://prove2.me/theorems/b721456a-80f5-50e8-acc0-5679ecbe2c6a
-- title:
--   Pointwise Cauchy–Riemann equations of a J̃-holomorphic map in symplectization coordinates
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level, $J$ a compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$. Let $u:\mathbb{C}\to\mathbb{R}^{2n+2}$ be differentiable at $z$ with $u(z)\neq0$ and $\partial_s u+\tilde J(u)\,\partial_t u=0$ at $z$. Write $a=a\circ u$ for the $\mathbb{R}$-coordinate and $w=\operatorname{pr}\circ u$ for the radial projection to $S$. Then at $z$
--   $$\partial_s a=\lambda_w(\partial_t w),\qquad \partial_t a=-\lambda_w(\partial_s w),$$
--   where $\lambda_x(v)=\tfrac12\,\omega_0(x,v)$ is the Liouville form.
--
--   Role: the pointwise Cauchy–Riemann equations of a $\tilde J$-holomorphic map in symplectization coordinates, needed with no global smoothness or energy hypothesis (for example on half-planes or at interior points of arbitrary open sets).
--
--   **Formalization Note** $\partial_s f(z)$ and $\partial_t f(z)$ are `ds f z = fderiv ℝ f z 1` and `dt f z = fderiv ℝ f z I`; the equation $\partial_s u+\tilde J(u)\partial_t u=0$ at $z$ is `JHolomorphic.dbarJ (Jtilde H J) u z = 0`; $a$ is `aCoord H` and $\operatorname{pr}$ is `proj H`.
-- source:
--   Standard; H. Hofer, Invent. Math. 114 (1993), Section 3 (equations for u = (a, w))

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The Cauchy–Riemann equations of a `J̃`-holomorphic map in the coordinates `(a, w)`, at a
single point. Let `u` be differentiable at `z` with `u z ≠ 0` and `∂̄_{J̃} u (z) = 0`, and write
`a = aCoord ∘ u`, `w = proj ∘ u`. Then `∂ₛa = λ_w(∂ₜw)` and `∂ₜa = -λ_w(∂ₛw)` at `z`, where
`λ_w(v) = ½ ω₀(w, v)` is the Liouville form. -/
theorem ds_aCoord_eq_liouville_dt_proj {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
      dt (fun z => aCoord H (u z)) z =
        -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  sorry

end FiniteEnergyPlane
