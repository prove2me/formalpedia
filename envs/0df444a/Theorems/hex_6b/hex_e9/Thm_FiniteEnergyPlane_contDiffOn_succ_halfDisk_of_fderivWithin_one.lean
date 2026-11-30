-- Prove2me | Theorems.hex_6b.hex_e9.Thm_FiniteEnergyPlane_contDiffOn_succ_halfDisk_of_fderivWithin_one
-- name    : FiniteEnergyPlane.contDiffOn_succ_halfDisk_of_fderivWithin_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:55:37.934831+00:00
-- url     : https://prove2.me/theorems/6be99ee2-47bb-5637-b8e5-4c441bc458bb
-- title:
--   A C¹ pseudoholomorphic half-disk is C^{n+1} once it and its tangential derivative are Cⁿ
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open and $J$ a smooth almost complex structure on $O$. Put
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\},\qquad D^+_0=\{|z|<1,\ \operatorname{Im}z>0\}.$$
--   Let $u$ be of class $C^1$ on $D^+$ with values in $O$, and $J$-holomorphic on $D^+_0$. Let $\partial_su(z)$ denote the derivative of $u$ within $D^+$ at $z$ in the direction $1$. If for some $n\in\mathbb N$ both $u$ and $z\mapsto\partial_su(z)$ are of class $C^n$ on $D^+$, then $u$ is of class $C^{n+1}$ on $D^+$.
--
--   Role: for pseudoholomorphic half-disks, regularity up to the real axis is controlled by the regularity of the single partial derivative $\partial_su$.
--
--   **Formalization Note** $\partial_su$ is `fderivWithin ℝ u {z | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1`; $C^k$ on $D^+$ is `ContDiffOn ℝ k _ {z | ‖z‖ < 1 ∧ 0 ≤ z.im}` with `k` a natural number cast.
-- source:
--   Standard; Cauchy–Riemann equation for pseudoholomorphic maps

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O ⊆ E`, and let `u` be `C¹` on the
half-disk `D⁺ = {|z| < 1, Im z ≥ 0}`, with values in `O`, and `J`-holomorphic on
`{|z| < 1, Im z > 0}`. If, for some `n ∈ ℕ`, both `u` and its derivative within `D⁺` in the real
direction, `z ↦ ∂ₛu(z)`, are `Cⁿ` on `D⁺`, then `u` is `C^{n+1}` on `D⁺`. -/
theorem contDiffOn_succ_halfDisk_of_fderivWithin_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
