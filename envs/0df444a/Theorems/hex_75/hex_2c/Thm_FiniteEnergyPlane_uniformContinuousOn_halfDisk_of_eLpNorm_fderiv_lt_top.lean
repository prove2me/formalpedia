-- Prove2me | Theorems.hex_75.hex_2c.Thm_FiniteEnergyPlane_uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top
-- name    : FiniteEnergyPlane.uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T10:48:16.488689+00:00
-- url     : https://prove2.me/theorems/752c02b8-c980-50de-aafe-187af91db0c3
-- title:
--   A W^{1,p} map (p > 2) on a half-disk is uniformly continuous on smaller half-disks
-- statement:
--   Let $p>2$, let $F$ be a complete real normed space, and for $\rho\in\mathbb R$ put
--   $$D_{\rho,0}=\{z\in\mathbb C:\ |z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $g:\mathbb C\to F$ be of class $C^1$ on $D_{\rho,0}$ with $Dg\in L^p(D_{\rho,0})$. Then for every $r<\rho$, $g$ is uniformly continuous on $D_{r,0}=\{|z|<r,\ \operatorname{Im}z>0\}$.
--
--   In particular $g$ extends continuously to the closed half-disk part $\{|z|<r,\ \operatorname{Im}z\ge0\}$, including the real axis.
--
--   Role: the half-disk form of the embedding $W^{1,p}\subset C^0$, $p>2$, with control up to the boundary line. It complements the uniform sup bound `FiniteEnergyPlane.exists_norm_le_halfDisk_of_eLpNorm_fderiv_le`.
--
--   **Formalization Note** The $L^p$ norm is `eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)` for Lebesgue measure restricted to $\{|z|<\rho,\ \operatorname{Im}z>0\}$, and finiteness is `< ⊤`. The conclusion is `UniformContinuousOn g {z : ℂ | ‖z‖ < r ∧ 0 < z.im}` for every `r < ρ`.
-- source:
--   Standard (Morrey's inequality); cf. D. Gilbarg and N. Trudinger, Elliptic Partial Differential Equations of Second Order, §7.8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform continuity on smaller half-disks from `W^{1,p}`, `p > 2`. For `ρ ∈ ℝ` let
`D₀ = {|z| < ρ, Im z > 0}`. Let `g` be a `C¹` map on `D₀` with values in a complete real normed
space, with `Dg ∈ L^p(D₀)`. Then for every `r < ρ`, `g` is uniformly continuous on the open
half-disk `{|z| < r, Im z > 0}`, up to the real axis (the modulus of continuity does not degenerate
near the axis). -/
theorem uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (g : ℂ → F)
    (hg : ContDiffOn ℝ 1 g {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hK : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, UniformContinuousOn g {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := by
  sorry

end FiniteEnergyPlane
