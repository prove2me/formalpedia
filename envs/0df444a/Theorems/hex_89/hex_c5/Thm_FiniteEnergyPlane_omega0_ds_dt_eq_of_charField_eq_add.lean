-- Prove2me | Theorems.hex_89.hex_c5.Thm_FiniteEnergyPlane_omega0_ds_dt_eq_of_charField_eq_add
-- name    : FiniteEnergyPlane.omega0_ds_dt_eq_of_charField_eq_add
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:27.090364+00:00
-- url     : https://prove2.me/theorems/89c58c3d-9cae-5313-9ccf-dc857456e63c
-- title:
--   Disks whose characteristic fields differ by a rotated gradient have equal area density
-- statement:
--   For a disk $f:\mathbb{C}\to\mathbb{R}^4$ write $V_f$ for its characteristic field on the parameter plane, $(ds\wedge dt)(V_f,\cdot)=f^*\lambda_0$, that is $V_f=\big(\lambda_0(\partial_t f),\,-\lambda_0(\partial_s f)\big)$, where $\lambda_0$ is the standard Liouville form and $\omega_0=d\lambda_0$.
--
--   Let $e,e':\mathbb{C}\to\mathbb{R}^4$ and $h:\mathbb{C}\to\mathbb{R}$ be of class $C^2$, and suppose that
--   $$V_{e'}=V_e+(\partial_t h,\,-\partial_s h)\quad\text{everywhere.}$$
--   Then $\omega_0(\partial_s e',\partial_t e')=\omega_0(\partial_s e,\partial_t e)$ at every point.
--
--   So changing the pulled-back Liouville form of a disk by an exact form leaves its $\omega_0$-area density unchanged.
--
--   **Formalization Note** The characteristic field is `charField`, the partial derivatives $\partial_s,\partial_t$ are `ds`, `dt` (derivatives in the directions $1$ and $i$), and $\omega_0$ is `omega0`. The vector $(a,b)$ is the complex number `⟨a, b⟩`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

/-- Two `C²` disks `e, e' : ℂ → V 1` whose characteristic fields differ by the rotated gradient
`(∂ₜh, -∂ₛh)` of a `C²` function `h` have the same `ω₀`-area density `ω₀(∂ₛe, ∂ₜe)` at every
point. -/
theorem omega0_ds_dt_eq_of_charField_eq_add (e e' : ℂ → V 1) (h : ℂ → ℝ)
    (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e') (hh : ContDiff ℝ 2 h)
    (hc : ∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) (z : ℂ) :
    omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z) := by
  sorry

end FiniteEnergyPlane
