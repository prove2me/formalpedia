-- Prove2me | Theorems.hex_8f.hex_3a.Thm_FiniteEnergyPlane_isJHolomorphicOn_tangent_fderivWithin_halfDisk
-- name    : FiniteEnergyPlane.isJHolomorphicOn_tangent_fderivWithin_halfDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:55:37.908162+00:00
-- url     : https://prove2.me/theorems/8f3a0141-fc46-5414-83a6-65c58a5d5fb1
-- title:
--   For a C² pseudoholomorphic half-disk, (u, ∂ₛu) is holomorphic in the interior for the tangent almost complex structure
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open and $J$ a smooth almost complex structure on $O$. Put
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\},\qquad D^+_0=\{|z|<1,\ \operatorname{Im}z>0\}.$$
--   Let $u$ be of class $C^2$ on $D^+$ with values in $O$, and $J$-holomorphic on $D^+_0$. Let $\partial_su(z)$ denote the derivative of $u$ within $D^+$ at $z$ in the direction $1$. Then the map $z\mapsto(u(z),\partial_su(z))$ is $J^T$-holomorphic on $D^+_0$, where $J^T$ is the tangent almost complex structure on $O\times E$,
--   $$J^T(x,y)(a,b)=(J(x)a,\ J(x)b+DJ(x)[y]\,a).$$
--
--   Role: the $s$-derivative of a pseudoholomorphic half-disk, paired with the map itself, is again pseudoholomorphic; the derivative is taken within $D^+$ so that the pair is defined up to the real axis.
--
--   **Formalization Note** $\partial_su$ is `fderivWithin ℝ u {z | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1`; $J^T$ is the function `fun x : E × E => ((J x.1).comp (fst ℝ E E)).prod ((J x.1).comp (snd ℝ E E) + (fderiv ℝ J x.1 x.2).comp (fst ℝ E E))`.
-- source:
--   C. Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009, Lecture 2

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O ⊆ E`, and let `u` be `C²` on the
half-disk `D⁺ = {|z| < 1, Im z ≥ 0}`, with values in `O`, and `J`-holomorphic on its interior
`D⁺₀ = {|z| < 1, Im z > 0}`. Write `∂ₛu` for the derivative of `u` within `D⁺` in the real direction.
Then `z ↦ (u(z), ∂ₛu(z))` is holomorphic on `D⁺₀` for the tangent structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)` on `O × E`. -/
theorem isJHolomorphicOn_tangent_fderivWithin_halfDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
      (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)) := by
  sorry

end FiniteEnergyPlane
