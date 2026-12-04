-- Prove2me | Theorems.hex_6c.hex_08.Thm_FiniteEnergyPlane_exists_lintegral_halfDisk_le_rpow_of_puncture
-- name    : FiniteEnergyPlane.exists_lintegral_halfDisk_le_rpow_of_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T10:06:54.942562+00:00
-- url     : https://prove2.me/theorems/6c081591-c0d0-5de4-98a1-305e270e631d
-- title:
--   Energy decay at a boundary puncture of a pseudoholomorphic half-disk with a linear totally real boundary condition
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subset E$ open, $J$ a smooth almost complex structure on $O$, and $L\subset E$ a linear subspace. For $\rho>0$ put $D^+=\{|z|<\rho,\ \operatorname{Im}z\ge 0\}$ and $D_0=\{|z|<\rho,\ \operatorname{Im}z>0\}$. Let $u:D^+\to O$ be continuous on $D^+$, smooth on $D^+\setminus\{0\}$ (up to the real axis), $J$-holomorphic on $D_0$, with
--   $$u(x)\in L,\qquad E=L\oplus J(u(x))L\qquad\text{for real }x\in D^+,$$
--   $$\int_{D_0}|Du|^2<\infty,\qquad \sup_{z\in D_0}|z|\,|Du(z)|<\infty .$$
--   Then the energy on small half-disks decays like a positive power of the radius: there are $\mu>0$, $0<r\le\rho$ and $K$ such that
--   $$\int_{\{|z|<s,\ \operatorname{Im}z>0\}}|Du|^2\;\le\;K\,s^{2\mu}\qquad\text{for all }0<s\le r.$$
--
--   Role: the quantitative input at a boundary puncture that upgrades finite energy to $Du\in L^p$ for some $p>2$ near the puncture, the starting point of boundary elliptic regularity there.
--
--   **Formalization Note** Smoothness on $D^+\setminus\{0\}$ is `ContDiffOn ℝ ∞` (derivatives within the set). $J$-holomorphic means $\partial_s u+J(u)\partial_t u=0$ (`IsJHolomorphicOn`). $|Du|$ is the operator norm of `fderiv ℝ u z`; integrals are lower Lebesgue integrals of `ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)`, and the decay bound is `ENNReal.ofReal (K * s ^ (2 * μ))` with a real power. The direct sum is `IsCompl L (L.map (J (u x)))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Energy decay at a boundary puncture of a pseudoholomorphic half-disk with linear totally real
boundary condition. Under the hypotheses of the boundary removable singularity theorem (`u`
continuous on `D⁺ = {|z| < ρ, Im z ≥ 0}` with values in `O`, smooth on `D⁺ \ {0}`, `J`-holomorphic
on `D₀ = {|z| < ρ, Im z > 0}`, `u(x) ∈ L` and `E = L ⊕ J(u(x)) L` for real `x`, finite energy on
`D₀` and `|z| ‖Du(z)‖` bounded on `D₀`), the energy of `u` on the half-disk of radius `s` decays
like a positive power of `s`: there are `μ > 0`, `0 < r ≤ ρ` and `K` with
`∫_{|z|<s, Im z>0} ‖Du‖² ≤ K s^{2μ}` for all `0 < s ≤ r`. -/
theorem exists_lintegral_halfDisk_le_rpow_of_puncture {E : Type*} [NormedAddCommGroup E]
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
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in {z : ℂ | ‖z‖ < s ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤
        ENNReal.ofReal (K * s ^ (2 * μ)) := by
  sorry

end FiniteEnergyPlane
