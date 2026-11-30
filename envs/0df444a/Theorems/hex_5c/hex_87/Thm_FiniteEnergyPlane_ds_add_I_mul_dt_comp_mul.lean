-- Prove2me | Theorems.hex_5c.hex_87.Thm_FiniteEnergyPlane_ds_add_I_mul_dt_comp_mul
-- name    : FiniteEnergyPlane.ds_add_I_mul_dt_comp_mul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T23:20:12.060648+00:00
-- url     : https://prove2.me/theorems/5c87fd86-481d-4c63-b739-a1b213389660
-- title:
--   The operator ∂ₛ + i∂ₜ of g(cζ) equals c̄ times (∂ₛg + i∂ₜg)(cz)
-- statement:
--   Let $g:\mathbb{C}\to\mathbb{C}$ be real-differentiable at $cz$, where $c,z\in\mathbb{C}$. Then the Cauchy–Riemann operator $\bar\partial=\partial_s+i\,\partial_t$ satisfies
--   $$\bar\partial\big(\zeta\mapsto g(c\zeta)\big)(z)=\bar c\;(\bar\partial g)(cz).$$
--
--   Role: the transformation rule of $\partial_s+i\partial_t$ under the linear substitution $\zeta\mapsto c\zeta$; for $|c|=1$ it describes how the operator interacts with rotations of the disk.
--
--   **Formalization Note** $\partial_s g(z)$ is `ds g z = fderiv ℝ g z 1` and $\partial_t g(z)$ is `dt g z = fderiv ℝ g z Complex.I`; $\bar c$ is `(starRingEnd ℂ) c`. Only real differentiability of $g$ at `c * z` is assumed.
-- source:
--   Elementary real analysis

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- For `g : ℂ → ℂ` real-differentiable at `c z`, the Cauchy–Riemann operator `∂ₛ + i ∂ₜ` of `ζ ↦ g (c ζ)`
at `z` equals `c̄` times `(∂ₛ g + i ∂ₜ g)(c z)`. -/
theorem ds_add_I_mul_dt_comp_mul (g : ℂ → ℂ) (c z : ℂ) (hg : DifferentiableAt ℝ g (c * z)) :
    ds (fun ζ => g (c * ζ)) z + Complex.I * dt (fun ζ => g (c * ζ)) z =
      (starRingEnd ℂ) c * (ds g (c * z) + Complex.I * dt g (c * z)) := by
  sorry

end FiniteEnergyPlane
