-- Prove2me | Theorems.hex_6c.hex_ac.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto
-- name    : FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T12:12:11.991334+00:00
-- url     : https://prove2.me/theorems/6cacd7a4-73b5-59d6-871d-399803bd951d
-- title:
--   Uniform L^p bound on second derivatives on boundary half-balls for J_nu-holomorphic half-disks with totally real boundary
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$, and let $J_\nu\to J$ in $C^\infty_{loc}(O)$, where $J$ and all $J_\nu$ are almost complex structures on $O$. Let $L\subseteq E$ be a linear subspace with $E=L\oplus J(x)L$ for every $x\in O\cap L$, and let $K_0\subseteq O$ be compact. Let $p>2$, $\rho\in\mathbb R$, $N_0\in\mathbb N$, $D=\{|z|<\rho,\ \operatorname{Im}z\ge0\}$, $D_0=\{|z|<\rho,\ \operatorname{Im}z>0\}$, and for $\nu\ge N_0$ let $u_\nu:\mathbb C\to E$ be $C^\infty$ on $D$, $J_\nu$-holomorphic on $D_0$, with $u_\nu(D)\subseteq K_0$, $u_\nu(z)\in L$ for $z\in D$ real, and $\sup_{\nu\ge N_0}\|Du_\nu\|_{L^p(D_0)}<\infty$.
--
--   Then for every $r<\rho$ there are $N_1\in\mathbb N$, $\varrho>0$ and $C_l\in\mathbb R$ such that
--   $$\|D^2u_\nu\|_{L^p(B(x_0,\varrho/2)\cap\{\operatorname{Im}z>0\})}\le C_l$$
--   for every $\nu\ge N_1$ and every real $x_0$ with $|x_0|\le r$.
--
--   Role: the boundary part of the uniform $W^{2,p}$ estimate on half-disks for converging sequences of $J$-holomorphic half-disks with totally real boundary condition (Hofer–Wysocki–Zehnder SFT XIII, half-disk compactness).
--
--   **Formalization Note** $D^2u_\nu$ is `fderiv ℝ (fderiv ℝ (u ν))`, norms are `eLpNorm _ (ENNReal.ofReal p) (volume.restrict _)`; the bound is `ENNReal.ofReal Cl`, the radius is called `rr` and the uniform first-derivative bound is an `ℝ≥0` constant. Almost complex structures and $C^\infty_{loc}$ convergence are `JHolomorphic.IsAlmostComplexOn` and `JHolomorphic.TendstoCInftyLocOn`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Finite energy planes / half-disk compactness (SFT XIII); cf. McDuff-Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^p` bound on second derivatives on small upper half-balls centred on the real axis,
for a tail of a sequence of `J_ν`-holomorphic half-disks with totally real boundary, `p > 2`. Let
`J_ν → J` in `C^∞_loc(O)` (almost complex structures), `L ⊆ E` with `E = L ⊕ J(x)L` for `x ∈ O ∩ L`,
`K₀ ⊆ O` compact, and for `ν ≥ N₀` let `u_ν` be `C^∞` on `D = {‖z‖ < ρ, Im z ≥ 0}`,
`J_ν`-holomorphic on `D₀ = {‖z‖ < ρ, Im z > 0}`, with values in `K₀`, `u_ν(x) ∈ L` on the real
axis and `‖Du_ν‖_{L^p(D₀)}` bounded uniformly. Then for every `r < ρ` there are `N₁`, `rr > 0` and
`Cl` with `‖D²u_ν‖_{L^p(B(x₀, rr/2) ∩ {Im z > 0})} ≤ Cl` for all `ν ≥ N₁` and all real `x₀` with
`|x₀| ≤ r`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ)
    (hu : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : ∀ ν ≥ N₀,
      JHolomorphic.IsJHolomorphicOn (Jν ν) {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} (u ν))
    (hmaps : ∀ ν ≥ N₀, Set.MapsTo (u ν) {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} K₀)
    (huL : ∀ ν ≥ N₀, ∀ z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}, z.im = 0 → u ν z ∈ L)
    (hbd : ∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) ≤ C)
    (r : ℝ) (hrρ : r < ρ) :
    ∃ N₁ : ℕ, ∃ rr : ℝ, 0 < rr ∧ ∃ Cl : ℝ, ∀ ν, N₁ ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal Cl := by
  sorry

end FiniteEnergyPlane
