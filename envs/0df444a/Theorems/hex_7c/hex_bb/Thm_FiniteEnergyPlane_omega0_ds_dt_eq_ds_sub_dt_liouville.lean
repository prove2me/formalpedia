-- Prove2me | Theorems.hex_7c.hex_bb.Thm_FiniteEnergyPlane_omega0_ds_dt_eq_ds_sub_dt_liouville
-- name    : FiniteEnergyPlane.omega0_ds_dt_eq_ds_sub_dt_liouville
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:30.284379+00:00
-- url     : https://prove2.me/theorems/7cbbb829-42e9-5ad2-b0e4-2c7d7e48409a
-- title:
--   The area density of a planar surface is the curl of its pulled-back Liouville form
-- statement:
--   Let $\lambda_0$ be the standard Liouville form on $\mathbb{R}^{2n+2}$ and $\omega_0=d\lambda_0$ the standard symplectic form. Let $f:\mathbb{C}\to\mathbb{R}^{2n+2}$ be of class $C^2$, with coordinates $z=s+it$ on $\mathbb{C}$. Then at every point
--   $$\omega_0(\partial_s f,\partial_t f)=\partial_s\big(\lambda_0(f)(\partial_t f)\big)-\partial_t\big(\lambda_0(f)(\partial_s f)\big).$$
--
--   In the language of forms this is $f^*\omega_0=d(f^*\lambda_0)$ for a $C^2$ map from the plane, written in coordinates. It relates the area density of a parametrized surface to the components of its pulled-back Liouville form.
--
--   **Formalization Note** $\mathbb{R}^{2n+2}$ is `V n`; $\lambda_0(x)(v)$ is `liouville x v` and $\omega_0$ is `omega0`. The partial derivatives $\partial_s,\partial_t$ are `ds`, `dt`, the derivatives in the directions $1$ and $i$.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- For a `C²` map `f : ℂ → V n`, the `ω₀`-area density of `f` is the curl of the pulled-back
Liouville form: `ω₀(∂ₛf, ∂ₜf) = ∂ₛ(λ₀(f)(∂ₜf)) - ∂ₜ(λ₀(f)(∂ₛf))`, that is `f*ω₀ = d(f*λ₀)`. -/
theorem omega0_ds_dt_eq_ds_sub_dt_liouville {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f)
    (z : ℂ) :
    omega0 (ds f z) (dt f z) =
      ds (fun y => liouville (f y) (dt f y)) z - dt (fun y => liouville (f y) (ds f y)) z := by
  sorry

end FiniteEnergyPlane
