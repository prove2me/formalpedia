-- Prove2me | Theorems.hex_72.hex_d4.Thm_FiniteEnergyPlane_exists_holoDisk_family_of_chartDbarOp_curve
-- name    : FiniteEnergyPlane.exists_holoDisk_family_of_chartDbarOp_curve
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T18:45:17.808988+00:00
-- url     : https://prove2.me/theorems/72d4a527-ac61-52d2-8b98-bac286c71818
-- title:
--   A smooth curve of small zeros of the chart Cauchy–Riemann operator gives a $C^l$ family of holomorphic disks with boundary on a surface
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   Let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ ("smooth tangent sections"), and $W^{1,4}\subset L^4(D)^2$ the closure of the 1-jets $(g,Dg)$ of the maps $g$ smooth on $\bar D$ (definition `FiniteEnergyPlane_DiskSobolevJets`). For a map $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ let $F_\Phi:W^{2,4}_T\to W^{1,4}$ be the chart Cauchy–Riemann operator of $\tilde J_0$: on a jet $x=(w,P,Q)$ it is the class of the 1-jet of $z\mapsto\big(\partial_s+\tilde J_0\,\partial_t\big)\big(\Phi(\cdot,v(\cdot))\big)(z)$ computed by the chain rule from $v(z)=w(z)$, $Dv(z)=P(z)$, $D^2v(z)=Q(z)$ (and $0$ when that class is not in $W^{1,4}$).
--
--   Let $r>0$, $K\ge0$, let $\Phi$ be smooth on $\bar D\times B_r(0)$ with $\Phi(z,0)=u_0(z)$ and $D_w\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$, and let $\gamma_S:\mathbb{R}\times\mathbb{R}^4\to\mathbb{C}$ be continuous with $|\gamma_S(t,w)-c_0(t)|\le K|w|$, such that $\gamma_S(t,w)\in D$ and $\Phi(e^{2\pi it},w)=e(\gamma_S(t,w))$ whenever $w\in T_t$ and $|w|<r$. Let $\xi$ be a smooth tangent section and $l\in\mathbb{N}$.
--
--   Then there is $\delta>0$ with the following property. Let $s>0$ and let $\gamma:\mathbb{R}\to W^{2,4}_T$ be $C^\infty$ on $(-s,s)$ with $\gamma(0)=0$, $\gamma'(0)=(\xi,D\xi,D^2\xi)$, and $\|\gamma(t)\|<\delta$ and $F_\Phi(\gamma(t))=0$ for $t\in(-s,s)$. Then there are $\varepsilon>0$ and a map $\Psi:\mathbb{R}\times\mathbb{C}\to\mathbb{R}^4$, of class $C^l$ on $(-\varepsilon,\varepsilon)\times\bar D$, with $\Psi(0,z)=u_0(z)$ and $\partial_\tau\Psi(0,z)=\xi(z)$ for $z\in\bar D$ (derivative within $(-\varepsilon,\varepsilon)\times\bar D$), such that for every $\tau\in(-\varepsilon,\varepsilon)$ the map $\Psi(\tau,\cdot)$ is smooth on $\bar D$, $\tilde J_0$-holomorphic on $D$, and has boundary loop $\Psi(\tau,e^{2\pi it})=e(c(t))$ for a continuous $c$ with $c(t)\in D$ for all $t$.
--
--   Role: turns a smooth one-parameter family of zeros of the chart operator into the local family of holomorphic disks through $u_0$ of `FiniteEnergyPlane.exists_contDiffOn_holoDisk_family_of_linearization_onto` (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. $W^{2,4}_T$ is `diskW2p e c₀`, $W^{1,4}$ is `diskW1p`, the jets are `diskJet2`, `diskJet1`, smooth tangent sections are `diskTangentSections e c₀`, and $F_\Phi$ is `chartDbarOp e c₀ Φ (Jtilde H J₀)`; both spaces carry the norm of the product of $L^4$ spaces. $\partial_\tau\Psi(0,z)$ is `fderivWithin ℝ Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-R: a smooth curve of small zeros of the chart operator through `0`, with velocity the
2-jet of a smooth tangent section `ξ`, gives a `C^l` family of smooth holomorphic disks with
boundary on `e`, through `u₀` with velocity `ξ`. -/
theorem exists_holoDisk_family_of_chartDbarOp_curve (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (γS : ℝ → V 1 → ℂ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hγS : Continuous (fun q : ℝ × V 1 => γS q.1 q.2))
    (hγSK : ∀ t v, ‖γS t v - c₀ t‖ ≤ K * ‖v‖)
    (hγSb : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γS t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γS t v))
    (ξ : ℂ → V 1) (hξ : ξ ∈ diskTangentSections e c₀) (hmem : diskJet2 ξ ∈ diskW2p e c₀)
    (l : ℕ) :
    ∃ δ > 0, ∀ (s : ℝ) (γ : ℝ → diskW2p e c₀), 0 < s → ContDiffOn ℝ ∞ γ (Set.Ioo (-s) s) →
      γ 0 = 0 → HasDerivAt γ ⟨_, hmem⟩ 0 →
      (∀ t ∈ Set.Ioo (-s) s, γ t ∈ ball 0 δ ∧ chartDbarOp e c₀ Φ (Jtilde H J₀) (γ t) = 0) →
      ∃ ε > 0, ∃ Ψ : ℝ × ℂ → V 1,
        ContDiffOn ℝ l Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Ψ (0, z) = u₀ z) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ Ψ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
        ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
          ContDiffOn ℝ ∞ (fun z => Ψ (τ, z)) (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Ψ (τ, z)) ∧
          Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Ψ (τ, ccwLoop 1 t) = e (c t) := by
  sorry

end FiniteEnergyPlane
