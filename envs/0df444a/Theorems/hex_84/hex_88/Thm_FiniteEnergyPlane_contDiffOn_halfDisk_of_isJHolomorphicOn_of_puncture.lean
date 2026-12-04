-- Prove2me | Theorems.hex_84.hex_88.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture
-- name    : FiniteEnergyPlane.contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T00:38:51.590232+00:00
-- url     : https://prove2.me/theorems/84887dad-9a59-55e4-9193-50db3d82a229
-- title:
--   Removable boundary puncture for pseudoholomorphic half-disks with a linear totally real boundary condition
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subset E$ open, $J$ a smooth almost complex structure on $O$, and $L\subset E$ a linear subspace. For $\rho>0$ put $D^+=\{|z|<\rho,\ \operatorname{Im}z\ge 0\}$ and $D_0=\{|z|<\rho,\ \operatorname{Im}z>0\}$. Let $u:D^+\to O$ be continuous on $D^+$, smooth on $D^+\setminus\{0\}$ (up to the real axis), $J$-holomorphic on $D_0$, with
--   $$u(x)\in L,\qquad E=L\oplus J(u(x))L\qquad\text{for real }x\in D^+,$$
--   $$\int_{D_0}|Du|^2<\infty,\qquad \sup_{z\in D_0}|z|\,|Du(z)|<\infty .$$
--   Then there is $r>0$ such that $u$ is smooth on $\{|z|<r,\ \operatorname{Im}z\ge0\}$, including at the boundary point $0$.
--
--   Role: the local form of the removable singularity theorem at a boundary puncture of a pseudoholomorphic curve with totally real boundary condition, in a chart where the totally real submanifold is linear.
--
--   **Formalization Note** Smoothness on $D^+\setminus\{0\}$ and on the smaller closed half-disk is `ContDiffOn ℝ ∞` (derivatives within the set). $J$-holomorphic means $\partial_s u+J(u)\partial_t u=0$ (`IsJHolomorphicOn`). $|Du|$ is the operator norm of `fderiv ℝ u z`; the integral is the lower Lebesgue integral of `ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)` over $D_0$, and the gradient bound is stated for points of $D_0$. The direct sum is `IsCompl L (L.map (J (u x)))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Removable puncture on the boundary of a pseudoholomorphic half-disk with linear totally real
boundary condition. Let `J` be a smooth almost complex structure on an open set `O` of a
finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace. For `ρ > 0` put
`D⁺ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous on `D⁺` with values
in `O`, smooth on `D⁺ \ {0}` (up to the real axis), `J`-holomorphic on `D₀`, with `u(z) ∈ L` and
`E = L ⊕ J(u(z)) L` for real `z ∈ D⁺`, with `∫_{D₀} ‖Du‖² < ∞` and with `|z| ‖Du(z)‖` bounded on
`D₀`. Then `u` is smooth on `{|z| < r, Im z ≥ 0}` for some `r > 0`, including at the point `0`. -/
theorem contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
