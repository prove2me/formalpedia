-- Prove2me | Theorems.hex_8a.hex_43.Thm_FiniteEnergyPlane_exists_norm_le_halfDisk_of_eLpNorm_fderiv_le
-- name    : FiniteEnergyPlane.exists_norm_le_halfDisk_of_eLpNorm_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T14:36:25.755635+00:00
-- url     : https://prove2.me/theorems/8a439126-c21c-5ab3-938b-6116a6d986ac
-- title:
--   Uniform sup bounds on half-disks from uniform W^{1,p} bounds, p > 2
-- statement:
--   Let $p>2$ and $\rho\in\mathbb R$. Put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^{+}_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $F$ be a real Banach space, $N_0\in\mathbb N$, and for $\nu\ge N_0$ let $f_\nu:\mathbb C\to F$ be $C^1$ on $D^+_\rho$ (up to the real axis) with
--   $$\|f_\nu\|_{L^p(D^+_{\rho,0})}\le C,\qquad \|Df_\nu\|_{L^p(D^+_{\rho,0})}\le C$$
--   for a constant $C$ independent of $\nu$. Then for every $r<\rho$ there is $M$ with $|f_\nu(z)|\le M$ for all $\nu\ge N_0$ and all $z\in D^+_\rho$ with $|z|\le r$, including points of the real axis.
--
--   Role: the half-disk counterpart of the interior statement `JHolomorphic.exists_norm_le_of_eLpNorm_fderiv_le`; it turns uniform $W^{1,p}$ bounds into uniform pointwise bounds up to the boundary line.
--
--   **Formalization Note** The $L^p$ norms are `eLpNorm … (ENNReal.ofReal p)` with respect to Lebesgue measure restricted to the open half-disk $D^+_{\rho,0}$; $Df_\nu$ is `fderiv ℝ (f ν)`, which on this open set agrees with the derivative within $D^+_\rho$. $C^1$ on $D^+_\rho$ is `ContDiffOn ℝ 1 (f ν) D`.
-- source:
--   Standard (Morrey's inequality); cf. D. Gilbarg and N. Trudinger, Elliptic Partial Differential Equations of Second Order, §7.8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform sup bounds on half-disks from uniform `W^{1,p}` bounds, `p > 2`. For `ρ > 0` put
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and let `D₀` be its interior part `{|z| < ρ, Im z > 0}`. Let `f_ν`, for
`ν ≥ N₀`, be `C¹` maps on `D⁺_ρ` with values in a complete real normed space such that the norms
`‖f_ν‖_{L^p(D₀)}` and `‖Df_ν‖_{L^p(D₀)}` are bounded uniformly in `ν`. Then for every `r < ρ` the
values `‖f_ν(z)‖`, `z ∈ D⁺_ρ`, `|z| ≤ r`, are bounded uniformly in `ν ≥ N₀`, including at points
of the real axis. -/
theorem exists_norm_le_halfDisk_of_eLpNorm_fderiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (f : ℕ → ℂ → F) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ 1 (f ν) D) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (f ν) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C ∧
      eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ M : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D, ‖z‖ ≤ r → ‖f ν z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
