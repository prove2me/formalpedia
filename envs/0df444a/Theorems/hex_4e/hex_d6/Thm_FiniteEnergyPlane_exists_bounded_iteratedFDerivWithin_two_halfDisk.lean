-- Prove2me | Theorems.hex_4e.hex_d6.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_two_halfDisk
-- name    : FiniteEnergyPlane.exists_bounded_iteratedFDerivWithin_two_halfDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T11:11:51.21188+00:00
-- url     : https://prove2.me/theorems/4ed602e7-c050-5974-ab13-752194cbd0ce
-- title:
--   Uniform second-derivative bounds up to a totally real boundary for pseudoholomorphic half-disks with bounded gradient
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subseteq E$ a linear subspace with $E=L\oplus J(x)L$ for all $x\in O\cap L$. For $\rho>0$ put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^{+}_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $N_0\in\mathbb N$ and, for $\nu\ge N_0$, let $u_\nu$ be $C^\infty$ on $D^+_\rho$ (up to the real axis), $J_\nu$-holomorphic on $D^+_{\rho,0}$, with values in a fixed compact $K_0\subseteq O$, with $u_\nu(z)\in L$ for real $z$, and with $\sup_{D^+_{\rho,0}}|Du_\nu|\le C$ for a constant $C$ independent of $\nu$. Then for every $r<\rho$ there are $N$ and $M$ such that
--   $$|D^2u_\nu(z)|\le M\qquad\text{for all }\nu\ge N\text{ and all }z\in D^+_\rho\text{ with }|z|\le r,$$
--   where $D^2u_\nu$ is the second derivative within $D^+_\rho$.
--
--   Role: the second-order a priori estimate up to a totally real boundary for sequences of pseudoholomorphic half-disks with uniformly bounded gradient; the condition $E=L\oplus J(x)L$ is assumed for the limit structure $J$ only.
--
--   **Formalization Note** $D^2u_\nu$ within $D^+_\rho$ is `iteratedFDerivWithin ℝ 2 (u ν) D`; $J_\nu$-holomorphy on $D^+_{\rho,0}$ is `JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)`; the gradient bound is stated with `fderiv` on the open set $D^+_{\rho,0}$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 24

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Filter
open scoped ContDiff

/-- Second derivatives up to a totally real boundary. Let `J_ν → J` in `C^∞_loc` be smooth almost
complex structures on an open set `O` of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear
subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}`. Let
`u_ν`, for `ν ≥ N₀`, be `C^∞` on `D⁺_ρ` and `J_ν`-holomorphic in its interior, with values in a fixed
compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with first derivative bounded uniformly in `ν`.
Then for every `r < ρ` there is `N` such that the second derivative of `u_ν` within `D⁺_ρ` is bounded on
`D⁺_ρ ∩ {|z| ≤ r}` uniformly in `ν ≥ N`. -/
theorem exists_bounded_iteratedFDerivWithin_two_halfDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
      ‖iteratedFDerivWithin ℝ 2 (u ν) D z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
