-- Prove2me | Theorems.hex_57.hex_6e.Thm_FiniteEnergyPlane_eventually_image_eq_of_holoDisk_family
-- name    : FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T19:43:23.419703+00:00
-- url     : https://prove2.me/theorems/576e107f-a6a1-5341-823e-e9f1440519bf
-- title:
--   Families of embedded holomorphic disks with boundary on a surface contain all nearby disks
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic, and let $r<\rho$. Let $u$ be an embedded $\tilde J$-holomorphic disk with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$.
--
--   Let $\varepsilon>0$ and let $\Phi\in C^1\big((-\varepsilon,\varepsilon)\times D,\ \mathbb{R}^4\big)$ be **any** map with $\Phi(0,\cdot)=u$ and injective derivative at every point, such that every $\Phi(\tau,\cdot)$ is an embedded $\tilde J$-holomorphic disk with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$. If $v_k$ are embedded $\tilde J$-holomorphic disks with boundary loops in $e(B_r)$ of winding number $1$ around $e(z_0)$ and $v_k\to u$ in $C^\infty(D)$, then for all large $k$ there is $\tau\in(-\varepsilon,\varepsilon)$ with
--   $$v_k(D)=\Phi(\tau,D).$$
--
--   Here $D$ is the closed unit disk. So every such one-parameter family through $u$ contains, up to reparametrization, all embedded holomorphic disks with boundary on $e$ that are close to $u$. It is the uniqueness half of the local description whose existence half is `FiniteEnergyPlane.exists_embeddedHoloDisk_family`.
--
--   **Formalization Note** The map $\Phi$ is prescribed on $(-\varepsilon,\varepsilon)\times D$ only; derivatives are taken within this set. $\Phi$ is not assumed injective. Convergence in $C^\infty(D)$ is `TendstoCInftyLocWithin v u (closedBall 0 1) ∅`: derivatives of every order within the closed disk converge uniformly on it. The radius $r<\rho$ ensures that $e$ is an embedding up to the boundary of the region containing the loops. The term embedded holomorphic disk is `IsEmbeddedHoloDisk` of `FiniteEnergyPlane_SpanningDisk`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 18

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 18. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one
characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk
with boundary loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Let `Φ` be any `C¹` family on
`(-ε, ε) × D` of such disks with `Φ(0, ·) = u` and injective derivative. If such disks `v_k` converge to `u`
in `C^∞` on the closed disk, then for all large `k` the image of `v_k` is the image of some `Φ(τ, ·)`. -/
theorem eventually_image_eq_of_holoDisk_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → V 1)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z)
    (hΦhol : ∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z)))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k))
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) :
    ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
      v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 := by
  sorry

end FiniteEnergyPlane
