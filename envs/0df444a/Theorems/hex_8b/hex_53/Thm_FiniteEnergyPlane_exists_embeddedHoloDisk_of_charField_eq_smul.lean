-- Prove2me | Theorems.hex_8b.hex_53.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_of_charField_eq_smul
-- name    : FiniteEnergyPlane.exists_embeddedHoloDisk_of_charField_eq_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T20:55:06.626111+00:00
-- url     : https://prove2.me/theorems/8b5316ef-5e1a-5c3c-8f88-5f9773510e4d
-- title:
--   An embedded pseudoholomorphic disk over a radial patch of the characteristic foliation
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$ and contact planes $\xi$, and let $\tilde J$ denote the symplectization structure on $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$ determined by a compatible $J$ on $\xi$. Let $e$ be a smooth map embedding the open disk of radius $\rho>1$ into $S$. For a disk $f$ write $V_f$ for its characteristic field on the parameter plane, $(ds\wedge dt)(V_f,\cdot)=f^*\lambda$. Suppose there are $r>0$, $c>0$ and a smooth map $\varphi:\mathbb{C}\to\mathbb{C}$, injective on the disk $|\zeta|<r$ with positive Jacobian there and mapping it into the open unit disk $\mathring D$, such that
--   $$V_{e\circ\varphi}(\zeta)=c\,\zeta\qquad(|\zeta|<r).$$
--   Then there are a compatible $J_0$ and an embedded $\tilde J_0$-holomorphic disk $u_0:\bar D\to\mathbb{R}\times S$ on the closed unit disk, with boundary loop in $\{0\}\times e(\mathring D)$ of winding number $1$ around $e(\varphi(0))$, whose projection to $S$ lies in $e(\mathring D)$.
--
--   So a radial patch of the characteristic foliation of an embedded disk is enough to produce, for a suitable compatible structure, an embedded holomorphic disk with boundary on the disk and winding once around the centre of the patch.
--
--   **Formalization Note** The hypotheses on $e$ are `IsEmbeddedDisk H e ρ`; the characteristic field is `charField`, the Jacobian is `LinearMap.det` of `fderiv ℝ φ ζ`; disks are `IsEmbeddedHoloDisk` with boundary set `ball 0 1`, and the projection to $S$ is `proj H`, as in `FiniteEnergyPlane_SpanningDisk`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 36; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Embedded pseudoholomorphic disks over a radial patch (Hofer (1993), Theorem 36; Hryniewicz
(2014), § 3.2). Let `e` embed the disk of radius `ρ > 1` into `S`, and let `φ` be an orientation-preserving
smooth chart of `ball 0 r` into the open unit disk in which the characteristic field of `e` is the radial
field `ζ ↦ c ζ`, `c > 0`. Then for some compatible `J₀` there is an embedded `J̃₀`-holomorphic disk with
boundary loop in `{0} × e(ball 0 1)`, winding once around `φ 0`, whose projection to `S` lies in
`e(ball 0 1)`. -/
theorem exists_embeddedHoloDisk_of_charField_eq_smul (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (φ : ℂ → ℂ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (hφi : Set.InjOn φ (ball 0 r)) (hφm : Set.MapsTo φ (ball 0 r) (ball 0 1))
    (hφd : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ))
    (hchar : ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e (φ ζ)) ζ = (c : ℂ) * ζ) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e (φ 0) (ball 0 1) u₀ ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∈ e '' ball 0 1 := by
  sorry

end FiniteEnergyPlane
