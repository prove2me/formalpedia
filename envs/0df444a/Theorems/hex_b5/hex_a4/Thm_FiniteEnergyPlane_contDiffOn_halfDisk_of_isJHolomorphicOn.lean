-- Prove2me | Theorems.hex_b5.hex_a4.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.contDiffOn_halfDisk_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:29:00.298787+00:00
-- url     : https://prove2.me/theorems/b5a4c702-395b-58cc-b3c5-957fd0bb8c12
-- title:
--   Pseudoholomorphic half-disks of class C¹ with totally real boundary values are smooth up to the boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J$ a smooth almost complex structure on $O$, and $L\subseteq E$ a linear subspace. Put
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\},\qquad D^+_0=\{|z|<1,\ \operatorname{Im}z>0\}.$$
--   Let $u:D^+\to O$ be of class $C^1$ and $J$-holomorphic on $D^+_0$, i.e. $\partial_su+J(u)\partial_tu=0$ there. Suppose that for every real $z\in D^+$ one has $u(z)\in L$ and $E=L\oplus J(u(z))L$. Then $u$ is $C^\infty$ on $D^+$, up to the real axis.
--
--   Role: boundary regularity for a single pseudoholomorphic half-disk with totally real boundary condition.
--
--   **Formalization Note** Smoothness on $D^+$ is `ContDiffOn ℝ ∞ u D` with `D = {z | ‖z‖ < 1 ∧ 0 ≤ z.im}`; $J$-holomorphy on $D^+_0$ is `JHolomorphic.IsJHolomorphicOn J D₀ u`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 22

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Hofer (1993), Theorem 22, in local form. Let `J` be a smooth almost complex structure on an open set `O`
of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u` be `C¹` on `D⁺`, `J`-holomorphic in its interior, with values in `O`,
with `u(z) ∈ L` for real `z`, and with `E = L ⊕ J(u(z)) L` at every real `z ∈ D⁺`. Then `u` is `C^∞` on
`D⁺`, up to the real axis. -/
theorem contDiffOn_halfDisk_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    ContDiffOn ℝ 1 u D → JHolomorphic.IsJHolomorphicOn J D₀ u → Set.MapsTo u D O →
    (∀ z ∈ D, z.im = 0 → u z ∈ L) →
    (∀ z ∈ D, z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) →
    ContDiffOn ℝ ∞ u D := by
  sorry

end FiniteEnergyPlane
