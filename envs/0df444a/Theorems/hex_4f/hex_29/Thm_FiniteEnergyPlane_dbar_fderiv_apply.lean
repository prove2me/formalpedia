-- Prove2me | Theorems.hex_4f.hex_29.Thm_FiniteEnergyPlane_dbar_fderiv_apply
-- name    : FiniteEnergyPlane.dbar_fderiv_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:31:30.581733+00:00
-- url     : https://prove2.me/theorems/4f290423-094f-54d0-93e0-6e03173e9af1
-- title:
--   Cauchy-Riemann operator of a derivative along a vector field
-- statement:
--   Let $f,V:\mathbb{C}\to\mathbb{C}$, with $f$ of class $C^2$ near $z$ and $V$ differentiable at $z$. Write $\bar\partial g=\partial_sg+i\,\partial_tg$. Then
--   $$\bar\partial\big(x\mapsto Df(x)V(x)\big)(z)=D(\bar\partial f)(z)\,V(z)+Df(z)\big(DV(z)1\big)+i\,Df(z)\big(DV(z)i\big).$$
--
--   Role: the Cauchy–Riemann operator applied to a derivative of $f$ along a vector field, expressed through the derivative of $\bar\partial f$ and first derivatives of $f$ only.
--
--   **Formalization Note** $Df(x)$ is `fderiv ℝ f x` (real derivative), $\partial_s g$, $\partial_t g$ are `ds g`, `dt g`, and $C^2$ near $z$ is `ContDiffAt ℝ 2 f z`.
-- source:
--   Elementary; used for the W^{2,p} boundary estimate of H. Hofer, Invent. Math. 114 (1993), § 3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The Cauchy–Riemann operator `∂ₛ + i ∂ₜ` applied to the derivative of `f` along a vector field `V`:
`∂̄(x ↦ Df(x) V(x))(z) = D(∂̄f)(z) V(z) + Df(z)(DV(z) 1) + i Df(z)(DV(z) i)`, for `f` of class `C²` near `z`
and `V` differentiable at `z`. -/
theorem dbar_fderiv_apply (f V : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z)
    (hV : DifferentiableAt ℝ V z) :
    ds (fun x => fderiv ℝ f x (V x)) z + Complex.I * dt (fun x => fderiv ℝ f x (V x)) z =
      fderiv ℝ (fun x => ds f x + Complex.I * dt f x) z (V z) +
        (fderiv ℝ f z (fderiv ℝ V z 1) + Complex.I * fderiv ℝ f z (fderiv ℝ V z Complex.I)) := by
  sorry

end FiniteEnergyPlane
