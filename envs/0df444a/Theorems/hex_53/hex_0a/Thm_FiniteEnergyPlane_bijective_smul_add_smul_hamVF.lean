-- Prove2me | Theorems.hex_53.hex_0a.Thm_FiniteEnergyPlane_bijective_smul_add_smul_hamVF
-- name    : FiniteEnergyPlane.bijective_smul_add_smul_hamVF
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:22.952546+00:00
-- url     : https://prove2.me/theorems/530a09a3-367a-5ed5-ab7d-d38e090bba2a
-- title:
--   A basis of R⁴ adapted to a star-shaped level
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $x\in S$, and $u,v\in\ker dH(x)$ with $\omega_0(u,v)\neq0$. Then $u$, $v$, the Hamiltonian vector $X_H(x)$ and the position vector $x$ form a basis of $\mathbb{R}^4$: the real-linear map
--   $$\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4,\qquad (p,c)\mapsto (\operatorname{Re}p)\,u+(\operatorname{Im}p)\,v+(\operatorname{Re}c)\,X_H(x)+(\operatorname{Im}c)\,x$$
--   is bijective.
--
--   This is used to show that a surface in $S$ on which $\omega_0$ is non-degenerate, thickened along $X_H$ and the radial direction, gives a local chart of $\mathbb{R}^4$.
--
--   **Formalization Note** $X_H$ is `hamVF H x`; the map is stated as a plain function on `ℂ × ℂ`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3 (Lemma 3.5)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- A basis of `ℝ⁴` adapted to a strictly star-shaped level. Let `x ∈ S` and let `u, v ∈ ker dH(x)`
with `ω₀(u, v) ≠ 0`. Then `u`, `v`, the Hamiltonian vector `X_H(x)` and the position vector `x`
form a basis of `V 1`: the linear map `(p, c) ↦ (Re p) u + (Im p) v + (Re c) X_H(x) + (Im c) x` from
`ℂ × ℂ` is bijective. -/
theorem bijective_smul_add_smul_hamVF (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V 1) (hx : x ∈ energySurface H) (u v : V 1) (hu : fderiv ℝ H x u = 0)
    (hv : fderiv ℝ H x v = 0) (huv : omega0 u v ≠ 0) :
    Function.Bijective
      (fun p : ℂ × ℂ => p.1.re • u + p.1.im • v + p.2.re • hamVF H x + p.2.im • x) := by
  sorry

end FiniteEnergyPlane
