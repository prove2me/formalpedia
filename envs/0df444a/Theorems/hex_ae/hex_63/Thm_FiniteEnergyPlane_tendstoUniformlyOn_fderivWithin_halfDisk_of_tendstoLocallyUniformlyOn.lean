-- Prove2me | Theorems.hex_ae.hex_63.Thm_FiniteEnergyPlane_tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:33:25.507483+00:00
-- url     : https://prove2.me/theorems/ae630885-ca99-5d4e-bd37-d42297d4a823
-- title:
--   Locally uniformly convergent pseudoholomorphic half-disks converge in C1 up to the boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subseteq E$ a linear subspace with $E=L\oplus J(x)L$ for every $x\in O\cap L$. Put $D^+=\{|z|<1,\ \mathrm{Im}\,z\ge 0\}$.
--
--   Let $u_\nu:D^+\to E$ be $C^1$ maps, $J_\nu$-holomorphic in the interior, with $u_\nu(z)\in L$ for real $z$. Suppose $u_\nu\to v$ locally uniformly on $D^+$, where $v$ is continuous with values in $O$. Then $v$ is $C^\infty$ on $D^+$, and $Du_\nu\to Dv$ uniformly on every compact subset of $D^+$, real boundary points included.
--
--   **Role.** The counterpart, up to a totally real boundary, of the interior statement `JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn`: $C^0_{loc}$ closeness of pseudoholomorphic half-disks upgrades to $C^1_{loc}$ closeness.
--
--   **Formalization note.** Derivatives are taken within the half-disk (`fderivWithin`). Neither an energy bound nor a derivative bound is a hypothesis.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic half-disks is `C¹` convergence up to the boundary. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with `u_ν(z) ∈ L` for
real `z`. If `u_ν → v` locally uniformly on `D⁺`, where `v` is continuous with values in `O`, then `v` is
`C^∞` on `D⁺` and the derivatives of `u_ν` within `D⁺` converge to that of `v`, uniformly on compact
subsets of `D⁺`. No energy or derivative bound is assumed. -/
theorem tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun ν => fderivWithin ℝ (u ν) D) (fderivWithin ℝ v D) atTop K := by
  sorry

end FiniteEnergyPlane
