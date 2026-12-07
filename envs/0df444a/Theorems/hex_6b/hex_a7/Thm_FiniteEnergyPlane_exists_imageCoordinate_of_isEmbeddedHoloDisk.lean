-- Prove2me | Theorems.hex_6b.hex_a7.Thm_FiniteEnergyPlane_exists_imageCoordinate_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:39:12.921598+00:00
-- url     : https://prove2.me/theorems/6ba72ce5-6b75-5285-9866-b6bd9417bd5b
-- title:
--   Embedded holomorphic disks near a given one admit a continuous real label that determines their image
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic, and let $r<\rho$. Let $u$ be an embedded $\tilde J$-holomorphic disk with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$.
--
--   Write $\mathcal M$ for the set of embedded $\tilde J$-holomorphic disks with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$, and for maps $w,w'$ smooth on the closed unit disk $\bar D$ let
--   $$d_1(w,w')=\sup_{z\in\bar D}\max\big(|w(z)-w'(z)|,\ \|Dw(z)-Dw'(z)\|\big),$$
--   with derivatives taken within $\bar D$. Then there are $\delta>0$ and a function $\theta$ from maps $\mathbb{C}\to\mathbb{R}^4$ to $\mathbb{R}$ such that:
--
--   1. if $w,w'\in\mathcal M$, $d_1(w,u)\le\delta$, $d_1(w',u)\le\delta$ and $\theta(w)=\theta(w')$, then $w(\bar D)=w'(\bar D)$;
--   2. for every $w\in\mathcal M$ with $d_1(w,u)\le\delta$ and every $\eta>0$ there is $\sigma>0$ such that $|\theta(w')-\theta(w)|<\eta$ for all $w'\in\mathcal M$ with $d_1(w',w)\le\sigma$.
--
--   So, near $u$, the images of the disks in $\mathcal M$ are labelled by one real number, continuously in $C^1(\bar D)$: the set of these images is at most one-dimensional near $u(\bar D)$.
--
--   Role: the local description of the embedded holomorphic disks near $u$ used by `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family` (Hofer 1993, Theorem 18).
--
--   **Formalization Note** $d_1(w,u)\le\delta$ is written pointwise: `∀ z ∈ closedBall 0 1, ‖w z - u z‖ ≤ δ ∧ ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ`. The label `θ : (ℂ → V 1) → ℝ` is defined on all maps; only its values on $\mathcal M$ matter. Membership in $\mathcal M$ is `IsEmbeddedHoloDisk H J e z₀ (ball 0 r)` of `FiniteEnergyPlane_SpanningDisk`. The hypotheses on $S$, $J$, $e$, $z_0$, $r$ and $u$ are those of `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk with boundary
loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Then there are `δ > 0` and a real function `θ` on
maps such that, among such disks `w` that are `δ`-close to `u` in `C¹` on the closed disk, `θ w` determines the
image `w(D̄)`, and `θ` is continuous at each of them for the `C¹` distance on the closed disk. -/
theorem exists_imageCoordinate_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ : ℝ) (θ : (ℂ → V 1) → ℝ), 0 < δ ∧
      (∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        θ w = θ w' → w '' closedBall 0 1 = w' '' closedBall 0 1) ∧
      (∀ w : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ∀ η > 0, ∃ σ > 0, ∀ w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          |θ w' - θ w| < η) := by
  sorry

end FiniteEnergyPlane
