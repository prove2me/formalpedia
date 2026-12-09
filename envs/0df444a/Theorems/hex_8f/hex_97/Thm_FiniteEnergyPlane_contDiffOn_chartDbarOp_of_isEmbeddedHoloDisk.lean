-- Prove2me | Theorems.hex_8f.hex_97.Thm_FiniteEnergyPlane_contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T18:45:21.718274+00:00
-- url     : https://prove2.me/theorems/8f97d306-1c9e-57e8-bfa4-b3b2e2f0314c
-- title:
--   The Cauchy–Riemann operator in a chart around a holomorphic disk is smooth near zero on $W^{2,4}_T$ and vanishes at zero
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   Let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ ("smooth tangent sections"), and $W^{1,4}\subset L^4(D)^2$ the closure of the 1-jets $(g,Dg)$ of the maps $g$ smooth on $\bar D$ (definition `FiniteEnergyPlane_DiskSobolevJets`). For a map $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ let $F_\Phi:W^{2,4}_T\to W^{1,4}$ be the chart Cauchy–Riemann operator of $\tilde J_0$: on a jet $x=(w,P,Q)$ it is the class of the 1-jet of $z\mapsto\big(\partial_s+\tilde J_0\,\partial_t\big)\big(\Phi(\cdot,v(\cdot))\big)(z)$ computed by the chain rule from $v(z)=w(z)$, $Dv(z)=P(z)$, $D^2v(z)=Q(z)$ (and $0$ when that class is not in $W^{1,4}$).
--
--   Let $r>0$ and let $\Phi$ be smooth on $\bar D\times B_r(0)$ with $\Phi(z,0)=u_0(z)$ for $z\in\bar D$. Then there is $\varepsilon>0$ such that $F_\Phi$ is $C^\infty$ on the ball of radius $\varepsilon$ around $0$ in $W^{2,4}_T$, and $F_\Phi(0)=0$.
--
--   Role: the nonlinear map whose zeros near $0$ are the holomorphic disks near $u_0$ with boundary on $e$, in the chart $\Phi$ (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. $W^{2,4}_T$ is `diskW2p e c₀`, $W^{1,4}$ is `diskW1p`, the jets are `diskJet2`, `diskJet1`, smooth tangent sections are `diskTangentSections e c₀`, and $F_\Phi$ is `chartDbarOp e c₀ Φ (Jtilde H J₀)`; both spaces carry the norm of the product of $L^4$ spaces.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-N: the chart Cauchy–Riemann operator is smooth near `0` and vanishes at `0`. -/
theorem contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z) :
    ∃ ε > 0, ContDiffOn ℝ ∞ (chartDbarOp e c₀ Φ (Jtilde H J₀)) (ball 0 ε) ∧
      chartDbarOp e c₀ Φ (Jtilde H J₀) 0 = 0 := by
  sorry

end FiniteEnergyPlane
