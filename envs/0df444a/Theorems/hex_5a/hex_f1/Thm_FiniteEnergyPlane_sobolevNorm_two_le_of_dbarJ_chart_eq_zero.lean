-- Prove2me | Theorems.hex_5a.hex_f1.Thm_FiniteEnergyPlane_sobolevNorm_two_le_of_dbarJ_chart_eq_zero
-- name    : FiniteEnergyPlane.sobolevNorm_two_le_of_dbarJ_chart_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T18:09:02.071648+00:00
-- url     : https://prove2.me/theorems/5af13db9-f93a-5285-a82a-bbe4db317565
-- title:
--   C¹-small holomorphic sections of a boundary chart are W^{2,p}-small
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$ and $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$; let $e$, $z_0$, $u_0$, $c_0$ be as in `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` ($u_0$ an embedded $\tilde J_0$-holomorphic disk whose boundary loop is $t\mapsto e(c_0(t))$). Let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be smooth on $\bar D\times B_r$ with $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$, where $D$ is the open and $\bar D$ the closed unit disk, and let $2<p<\infty$.
--
--   Then there are $\rho_1>0$ and $K\ge0$ such that every $\xi$ smooth on $\bar D$ with
--   - $\xi(e^{2\pi it})$ tangent to $e$ at $c_0(t)$ for every $t$,
--   - $z\mapsto\Phi(z,\xi(z))$ $\tilde J_0$-holomorphic on $D$,
--   - $|\xi|\le s$ on $\bar D$ and $\|D\xi\|\le s$ on $D$ for some $s\le\rho_1$,
--
--   satisfies
--   $$\|\xi\|_{W^{2,p}(D)}\le K\,s .$$
--
--   Role: for holomorphic sections of the chart with tangent boundary values, $C^1$-smallness implies $W^{2,p}$-smallness with a linear bound; used for local uniqueness of embedded holomorphic disks (Hofer 1993, Theorem 18).
--
--   **Formalization Note** The hypotheses on $\Phi$ are those of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates`. The norm is `DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ` in `ℝ≥0∞`, and the bound is `K * ENNReal.ofReal s`. Tangency is `ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))`; holomorphy is `JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0` on `ball 0 1`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Setting as in `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates`: `Φ` is
smooth on `closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity,
and `2 < p < ∞`. There are `ρ₁ > 0` and `K` such that every `ξ` smooth on the closed unit disk, tangent
to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `w ↦ Φ (w, ξ w)` `J̃₀`-holomorphic on the open
disk `D`, `‖ξ‖ ≤ s` on the closed disk and `‖Dξ‖ ≤ s` on `D` for some `s ≤ ρ₁`, satisfies
`‖ξ‖_{W^{2,p}(D)} ≤ K s`. -/
theorem sobolevNorm_two_le_of_dbarJ_chart_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ K * ENNReal.ofReal s := by
  sorry

end FiniteEnergyPlane
