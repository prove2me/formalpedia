-- Prove2me | Theorems.hex_50.hex_1e.Thm_FiniteEnergyPlane_isJHolomorphicOn_of_chartDbarMap_fst_eq_zero
-- name    : FiniteEnergyPlane.isJHolomorphicOn_of_chartDbarMap_fst_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:39:33.114574+00:00
-- url     : https://prove2.me/theorems/501e3daf-a6d7-51c5-a4b8-aaa35f5e7b7f
-- title:
--   Zeros of the chart Cauchy–Riemann map with a $C^1$ representative are holomorphic disks
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$. For $\Phi:\mathbb{C}\times V\to V$ and a field $J$ of linear maps of $V$, let $F_{\Phi,J}$ (`chartDbarMap Φ J`) send an $L^4$ 2-jet $x=(w,P,Q)$ to the $L^4$ classes of $z\mapsto\big(\partial_s+J\,\partial_t\big)\big(\Phi(\cdot,v(\cdot))\big)(z)$ and of its $z$-derivative, computed by the chain rule from $v(z)=w(z)$, $Dv(z)=P(z)$, $D^2v(z)=Q(z)$ (each class $0$ when the function is not in $L^4$).
--
--   Let $r>0$, let $\Phi$ be smooth on $\bar D\times B_r(0)$, and let $J$ be continuous on an open set $O\subseteq V$. Let $x=(x_0,x_1,x_2)$ be an $L^4$ 2-jet on $D$ and let $v$ be $C^1$ on $\bar D$ with $x_0=v$ and $x_1=Dv$ almost everywhere on $D$, $|v(z)|<r$ and $\Phi(z,v(z))\in O$ for $z\in\bar D$. If the first component of $F_{\Phi,J}(x)$ is $0$, then $u=\Phi(\cdot,v(\cdot))$ is $J$-holomorphic on $D$: it is differentiable at every $z\in D$ and $\partial_su+J(u)\partial_tu=0$ there.
--
--   Role: converts a zero of the Cauchy–Riemann operator on $W^{2,4}_T$ in the chart $\Phi$ into a $J$-holomorphic disk (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $V=\mathbb{R}^4$ is `V 1`, $\bar D$ is `closedBall 0 1`, the measure on $D$ is `diskMeasure`, $L^4$ 2-jets are `DiskJet2`, $F_{\Phi,J}$ is `chartDbarMap Φ J`, $Dv$ is `iteratedFDeriv ℝ 1 v`, and $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- zeros of the chart Cauchy–Riemann map with a `C¹` representative are holomorphic. Let `Φ` be
smooth on `D × B_r` and `J` continuous on an open set `O`. Let `x = (x₀, x₁, x₂)` be an `L⁴` 2-jet and
`v` a map `C¹` on `D` with `x₀ = v` and `x₁ = Dv` a.e. on the open disk, `v(D) ⊆ B_r` and
`Φ(z, v z) ∈ O` on `D`. If the first component of `chartDbarMap Φ J x` vanishes, then
`z ↦ Φ(z, v z)` is `J`-holomorphic on the open unit disk. -/
theorem isJHolomorphicOn_of_chartDbarMap_fst_eq_zero (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContinuousOn J O)
    (x : DiskJet2) (v : ℂ → V 1) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hv0 : (x.1 : ℂ → V 1) =ᵐ[diskMeasure] v)
    (hv1 : (x.2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v)
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hvO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ∈ O)
    (h0 : (chartDbarMap Φ J x).1 = 0) :
    JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, v z)) := by
  sorry

end FiniteEnergyPlane
