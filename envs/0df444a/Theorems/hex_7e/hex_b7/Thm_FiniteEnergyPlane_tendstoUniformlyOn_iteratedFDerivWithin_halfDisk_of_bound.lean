-- Prove2me | Theorems.hex_7e.hex_b7.Thm_FiniteEnergyPlane_tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:22:29.404083+00:00
-- url     : https://prove2.me/theorems/7eb742a0-c319-5fb5-91c1-e2f482866c3f
-- title:
--   Pointwise convergent pseudoholomorphic half-disks with bounded derivative converge smoothly up to the boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subseteq E$ a linear subspace with $E=L\oplus J(x)L$ for every $x\in O\cap L$. Put $D^+=\{|z|<1,\ \mathrm{Im}\,z\ge 0\}$.
--
--   Let $u_\nu:D^+\to E$ be $C^1$ maps, $J_\nu$-holomorphic in the interior, with values in a fixed compact $K_0\subseteq O$, with $u_\nu(z)\in L$ for real $z$ and $\|Du_\nu\|\le C$ for all $\nu$. If $u_\nu\to v$ pointwise on $D^+$, then $v$ is $C^\infty$ on $D^+$ and, for every $m$, $D^m u_\nu\to D^m v$ uniformly on every compact subset of $D^+$ (derivatives within $D^+$, so up to the real axis).
--
--   **Role.** Full-sequence form of the half-disk compactness theorem, for use when the limit is already known. It serves the $C^1$ comparison of nearby punctured disks in Hofer–Wysocki–Zehnder (1999), § 11.
--
--   **Formalization note.** Derivatives are `iteratedFDerivWithin` in the half-disk; the interior Cauchy–Riemann equation is `JHolomorphic.IsJHolomorphicOn`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Pointwise convergence of pseudoholomorphic half-disks with bounded first derivatives is `C^∞_loc`
convergence. Let `J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a
finite-dimensional space `E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`.
Put `D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with values in a
fixed compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with uniformly bounded first derivative. If
`u_ν → v` pointwise on `D⁺`, then `v` is `C^∞` on `D⁺` and every derivative of `u_ν` within `D⁺`
converges to that of `v`, uniformly on compact subsets of `D⁺`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ z ∈ D, Tendsto (fun ν => u ν z) atTop (𝓝 (v z))) →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun ν => iteratedFDerivWithin ℝ m (u ν) D) (iteratedFDerivWithin ℝ m v D) atTop K := by
  sorry

end FiniteEnergyPlane
