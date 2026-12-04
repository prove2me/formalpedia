-- Prove2me | Theorems.hex_d2.hex_df.Thm_FiniteEnergyPlane_contDiffOn_two_halfDisk_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.contDiffOn_two_halfDisk_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:55:37.966442+00:00
-- url     : https://prove2.me/theorems/d2df0aee-d070-554d-af80-e103eadbaf1b
-- title:
--   Pseudoholomorphic half-disks of class C¹ with totally real boundary values are C² up to the boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J$ a smooth almost complex structure on $O$, and $L\subseteq E$ a linear subspace. Put
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\},\qquad D^+_0=\{|z|<1,\ \operatorname{Im}z>0\}.$$
--   Let $u:D^+\to O$ be of class $C^1$ and $J$-holomorphic on $D^+_0$, i.e. $\partial_su+J(u)\partial_tu=0$ there. Suppose that for every real $z$ with $|z|<1$ one has $u(z)\in L$ and $E=L\oplus J(u(z))L$. Then $u$ is of class $C^2$ on $D^+$, up to the real axis.
--
--   Role: the first gain of regularity at a totally real boundary for a single pseudoholomorphic half-disk.
--
--   **Formalization Note** $C^k$ on $D^+$ is `ContDiffOn ℝ k u {z | ‖z‖ < 1 ∧ 0 ≤ z.im}`; $J$-holomorphy on $D^+_0$ is `JHolomorphic.IsJHolomorphicOn J {z | ‖z‖ < 1 ∧ 0 < z.im} u`; $E=L\oplus BL$ is `IsCompl L (L.map (B : E →ₗ[ℝ] E))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 22

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O` of a finite-dimensional real
vector space `E`, and `L ⊆ E` a linear subspace. Let `u` be `C¹` on the half-disk
`D⁺ = {|z| < 1, Im z ≥ 0}`, `J`-holomorphic in `{|z| < 1, Im z > 0}`, with values in `O`, with
`u(z) ∈ L` for real `z`, and with `E = L ⊕ J(u(z)) L` at every real `z ∈ D⁺`. Then `u` is `C²` on
`D⁺`, up to the real axis. -/
theorem contDiffOn_two_halfDisk_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) :
    ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
