-- Prove2me | Theorems.hex_95.hex_b4.Thm_FiniteEnergyPlane_exists_contDiffOn_chartDbarMap
-- name    : FiniteEnergyPlane.exists_contDiffOn_chartDbarMap
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-09T21:19:49.499311+00:00
-- url     : https://prove2.me/theorems/95b449df-ec16-5f7b-b300-5022318b4990
-- title:
--   Smoothness of the chart Cauchy-Riemann map on W^{2,4} jets near zero
-- statement:
--   Let $\overline{\mathbb D}\subset\mathbb C$ be the closed unit disk, $B_r\subset\mathbb R^4$ the open ball of radius $r$ about $0$, let $\Phi:\overline{\mathbb D}\times B_r\to\mathbb R^4$ be $C^\infty$, and let $J$ be a $C^\infty$ field of endomorphisms of $\mathbb R^4$ on a set $O\subset\mathbb R^4$. For a 2-jet $(v,Dv,D^2v)$, the chart Cauchy–Riemann map `chartDbarMap Φ J` returns the 1-jet of $\partial_s u+J(u)\,\partial_t u$, $u(z)=\Phi(z,v(z))$, $z=s+it$.
--
--   Assume $r>0$, $O$ is open and $\Phi(z,0)\in O$ for every $z\in\overline{\mathbb D}$. Let $e:\mathbb C\to\mathbb R^4$, $c_0:\mathbb R\to\mathbb C$, and let $W^{2,4}_T$ (`diskW2p e c₀`) be the closure, in the space of $L^4$ 2-jets on the open unit disk, of the jets of maps smooth on $\overline{\mathbb D}$ with boundary values $v(e^{2\pi it})\in\operatorname{range}De(c_0(t))$.
--
--   Then there is $\delta>0$ such that `chartDbarMap Φ J`, as a map from $W^{2,4}_T$ to the Banach space of $L^4$ 1-jets, is $C^\infty$ on the ball of radius $\delta$ about $0$.
--
--   Role: smoothness of the nonlinear Cauchy–Riemann operator in a chart, between Sobolev spaces on the disk with a linear boundary condition.
--
--   **Formalization Note** The spaces are `DiskJet2` and `DiskJet1`, products of `Lp` spaces with exponent 4 for Lebesgue measure on the open unit disk. No condition $J^2=-1$ is assumed. The target here is the full 1-jet space `DiskJet1`.
-- source:
--   Standard (smoothness of the nonlinear Cauchy-Riemann operator between Sobolev spaces); cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, AMS, 2nd ed., Section 3.1 and Appendix B

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Near `0`, the chart Cauchy–Riemann map is `C^∞` from `W^{2,4}_T` to the space of `L⁴` 1-jets on
the unit disk. Here `Φ` is smooth on `D × B_r` (`D` the closed unit disk) and `J` is smooth on an open
set `O` containing `Φ(z, 0)` for every `z ∈ D`. -/
theorem exists_contDiffOn_chartDbarMap (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun x : diskW2p e c₀ => chartDbarMap Φ J (x : DiskJet2))
      (ball 0 δ) := by
  sorry

end FiniteEnergyPlane
