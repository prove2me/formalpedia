-- Prove2me | Theorems.hex_56.hex_bb.Thm_FiniteEnergyPlane_exists_chartDbarMap_mem_diskW1p
-- name    : FiniteEnergyPlane.exists_chartDbarMap_mem_diskW1p
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:39:37.182485+00:00
-- url     : https://prove2.me/theorems/56bbc95d-381b-5c19-858e-c799ba82cf2c
-- title:
--   Near zero, the chart Cauchy–Riemann map sends $W^{2,4}_T$ into $W^{1,4}$
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$. Given $e:\mathbb{C}\to V$ and $c_0:\mathbb{R}\to\mathbb{C}$, let $T_t=\operatorname{range}De(c_0(t))$, let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the span of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$, and $W^{1,4}\subset L^4(D)^2$ the closure of the span of the 1-jets $(g,Dg)$ of the maps $g$ smooth on $\bar D$ (definition `FiniteEnergyPlane_DiskSobolevJets`); both carry the norm of the product of $L^4$ spaces. For $\Phi:\mathbb{C}\times V\to V$ and a field $J$ of linear maps of $V$, let $F_{\Phi,J}$ (`chartDbarMap Φ J`) send an $L^4$ 2-jet $x=(w,P,Q)$ to the $L^4$ classes of $z\mapsto\big(\partial_s+J\,\partial_t\big)\big(\Phi(\cdot,v(\cdot))\big)(z)$ and of its $z$-derivative, computed by the chain rule from $v(z)=w(z)$, $Dv(z)=P(z)$, $D^2v(z)=Q(z)$ (each class $0$ when the function is not in $L^4$).
--
--   Let $r>0$, let $\Phi$ be smooth on $\bar D\times B_r(0)$, and let $J$ be smooth on an open set $O\subseteq V$ with $\Phi(z,0)\in O$ for all $z\in\bar D$. Then there is $\delta>0$ such that $F_{\Phi,J}(x)\in W^{1,4}$ for every $x\in W^{2,4}_T$ with $\|x\|<\delta$.
--
--   Role: on a neighbourhood of $0$ the operator `chartDbarOp` is given by `chartDbarMap` itself, so its zeros there are genuine solutions (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $V=\mathbb{R}^4$ is `V 1`, $\bar D$ is `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`, $W^{2,4}_T$ is `diskW2p e c₀`, $W^{1,4}$ is `diskW1p`, $L^4$ 2-jets are `DiskJet2`, the measure on $D$ is `diskMeasure`, and $F_{\Phi,J}$ is `chartDbarMap Φ J`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- near `0`, the chart Cauchy–Riemann map sends `W^{2,4}_T` into `W^{1,4}`. Let `Φ` be smooth
on `D × B_r` (`D` the closed unit disk) and `J` smooth on an open set `O` containing `Φ(z, 0)` for every
`z ∈ D`. Then there is `δ > 0` with `chartDbarMap Φ J x ∈ W^{1,4}` for every `x ∈ W^{2,4}_T` with
`‖x‖ < δ`. -/
theorem exists_chartDbarMap_mem_diskW1p (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ∀ x : diskW2p e c₀, ‖x‖ < δ → chartDbarMap Φ J (x : DiskJet2) ∈ diskW1p := by
  sorry

end FiniteEnergyPlane
