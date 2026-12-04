-- Prove2me | Theorems.hex_b7.hex_43.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:25:36.967188+00:00
-- url     : https://prove2.me/theorems/b743f9a6-e316-5d89-9149-74d942015370
-- title:
--   Second derivatives in L^p near each boundary point of a W^{1,p} pseudoholomorphic half-disk with totally real boundary, p > 2
-- statement:
--   Let $p>2$. Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J$ a smooth almost complex structure on $O$, and $L\subseteq E$ a linear subspace. For $\rho\in\mathbb R$ put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^+_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $u:D^+_\rho\to O$ be continuous on $D^+_\rho$, of class $C^\infty$ and $J$-holomorphic on $D^+_{\rho,0}$ (i.e. $\partial_su+J(u)\partial_tu=0$ there), with $Du\in L^p(D^+_{\rho,0})$. Suppose that for every real $z$ with $|z|<\rho$ one has $u(z)\in L$ and $E=L\oplus J(u(z))L$. Then for every direction $e\in\mathbb C$ and every real $x_0$ with $|x_0|<\rho$ there is $\delta>0$ such that
--   $$D\big(Du(\cdot)\,e\big)\in L^p\big(\{z:\ |z-x_0|<\delta,\ \operatorname{Im}z>0\}\big).$$
--
--   Role: the local form, at a single boundary point, of the $W^{2,p}$ regularity up to a totally real boundary stated in `FiniteEnergyPlane.eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn`.
--
--   **Formalization Note** The $L^p$ norms are `eLpNorm … (ENNReal.ofReal p)` for Lebesgue measure restricted to $\{|z|<\rho,\ \operatorname{Im}z>0\}$ and to `ball (x₀ : ℂ) δ ∩ {z | 0 < z.im}`, and finiteness is `< ⊤`. $Du$ is `fderiv ℝ u`, and $D(Du(\cdot)\,e)$ is `fderiv ℝ (fun z => fderiv ℝ u z e)`. $E=L\oplus BL$ is `IsCompl L (L.map (B : E →ₗ[ℝ] E))`. The direction $e$ is fixed before $\delta$ is chosen.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, §4 (boundary regularity); D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Second derivatives in `L^p` near a boundary point of a totally real boundary, `p > 2`. Let `J`
be a smooth almost complex structure on an open set `O` of a finite-dimensional real vector space
`E`, and `L ⊆ E` a linear subspace. For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and
`D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous on `D⁺_ρ` with values in `O`, `C^∞` and
`J`-holomorphic on `D₀`, with `u(z) ∈ L` and `E = L ⊕ J(u(z)) L` for real `z ∈ D⁺_ρ`, and with
`Du ∈ L^p(D₀)`. Then for every direction `e ∈ ℂ` and every real `x₀` with `|x₀| < ρ` there is
`δ > 0` with `D(Du(·) e) ∈ L^p` on the upper half-ball `{|z - x₀| < δ, Im z > 0}`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (e : ℂ) (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) < ⊤ := by
  sorry

end FiniteEnergyPlane
