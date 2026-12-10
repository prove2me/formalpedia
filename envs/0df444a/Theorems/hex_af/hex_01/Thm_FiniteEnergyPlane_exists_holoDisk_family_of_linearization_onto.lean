-- Prove2me | Theorems.hex_af.hex_01.Thm_FiniteEnergyPlane_exists_holoDisk_family_of_linearization_onto
-- name    : FiniteEnergyPlane.exists_holoDisk_family_of_linearization_onto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:37:34.625956+00:00
-- url     : https://prove2.me/theorems/af0166fd-5435-5ccc-9d6b-5c1eb31ee20f
-- title:
--   A one-parameter family of holomorphic disks with boundary on a surface, tangent to a kernel element of an onto linearization
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. Assume that for every $f$ smooth on $\bar D$ there is $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ and $L\eta=f$ on $D$. Let $\zeta$ be smooth on $\bar D$ with $\zeta(e^{2\pi it})\in T_t$ for all $t$ and $L\zeta=0$ on $D$, let $l\in\mathbb{N}$ and $\delta>0$.
--
--   Then there are $\varepsilon>0$ and a map $\Phi:\mathbb{R}\times\mathbb{C}\to\mathbb{R}^4$, of class $C^l$ on $(-\varepsilon,\varepsilon)\times\bar D$, with $\Phi(0,z)=u_0(z)$ and $\partial_\tau\Phi(0,z)=\zeta(z)$ for $z\in\bar D$ (derivative within $(-\varepsilon,\varepsilon)\times\bar D$), such that for every $\tau\in(-\varepsilon,\varepsilon)$ the map $u_\tau=\Phi(\tau,\cdot)$
--   * is smooth on $\bar D$ and $\tilde J_0$-holomorphic on $D$;
--   * has boundary loop $u_\tau(e^{2\pi it})=e(c(t))$ for a continuous $c$ with $c(t)\in D$ and $|c(t)-c_0(t)|\le\delta$ for all $t$;
--   * satisfies $|u_\tau(z)-u_0(z)|\le\delta$ and $\|Du_\tau(z)-Du_0(z)\|\le\delta$ for all $z\in\bar D$.
--
--   Role: with a kernel element transverse to $u_0$ this gives the local one-parameter family of embedded holomorphic disks through $u_0$ in `FiniteEnergyPlane.exists_embeddedHoloDisk_family` (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`, and derivatives on $\bar D$ are `fderivWithin ℝ · (closedBall 0 1)`. $\partial_\tau\Phi(0,z)$ is `fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 17 (the family). Let `e` embed the disk of radius `ρ > 1` into `S` with exactly
one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Assume that the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, on smooth vector fields along
`u₀` tangent to `e` along the boundary, is onto the smooth maps on the closed unit disk, and let `ξ` be a
smooth vector field along `u₀`, tangent to `e` along the boundary, in the kernel of this linearization.
Then for every `l` and every `δ > 0` there are `ε > 0` and a `C^l` map `Φ` on `(-ε, ε) × D̄` with
`Φ(0, ·) = u₀` and `∂_τ Φ(0, ·) = ξ` such that every `Φ(τ, ·)` is smooth on the closed unit disk,
`J̃₀`-holomorphic on the open disk, has boundary loop `t ↦ e (c t)` for a continuous loop `c` in the open
unit disk uniformly `δ`-close to `c₀`, and is, together with its derivative (within the closed disk),
uniformly `δ`-close to `u₀` and its derivative on the closed disk. -/
theorem exists_holoDisk_family_of_linearization_onto (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧
        (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (τ, z) - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ (fun z => Φ (τ, z)) (closedBall 0 1) z -
            fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
