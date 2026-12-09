-- Prove2me | Theorems.hex_6d.hex_cc.Thm_FiniteEnergyPlane_exists_chartDbarMap_diskJet2_eq
-- name    : FiniteEnergyPlane.exists_chartDbarMap_diskJet2_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-09T21:14:09.107033+00:00
-- url     : https://prove2.me/theorems/6dccd1fc-c20f-5acf-9b12-614c760f3691
-- title:
--   The chart Cauchy-Riemann map on the jet of a smooth section
-- statement:
--   Let $\overline{\mathbb D}\subset\mathbb C$ be the closed unit disk, $B_r\subset\mathbb R^4$ the open ball of radius $r$ about $0$, let $\Phi:\overline{\mathbb D}\times B_r\to\mathbb R^4$ be $C^\infty$, and let $J$ be a $C^\infty$ field of endomorphisms of $\mathbb R^4$ on a set $O\subset\mathbb R^4$. For a 2-jet $(v,Dv,D^2v)$, the chart Cauchy–Riemann map `chartDbarMap Φ J` returns the 1-jet of $\partial_s u+J(u)\,\partial_t u$, $u(z)=\Phi(z,v(z))$, $z=s+it$.
--
--   Assume $\Phi(q)\in O$ for every $q\in\overline{\mathbb D}\times B_r$. Let $v$ be $C^\infty$ on $\overline{\mathbb D}$ with $|v(z)|<r$ for every $z\in\overline{\mathbb D}$.
--
--   Then there is a map $g$, $C^\infty$ on $\overline{\mathbb D}$, such that $g(z)=\partial_s u(z)+J(u(z))\,\partial_t u(z)$ on the open disk, written as `chartDbarPoint Φ J (z, v z, Dv z)`, and the chart Cauchy–Riemann map sends the $L^4$ 2-jet of $v$ to the $L^4$ 1-jet of $g$.
--
--   Role: identifies the operator defined on abstract $L^4$ jets with the classical one on smooth sections.
--
--   **Formalization Note** The jets are `diskJet2 v` and `diskJet1 g`, classes in $L^4$ of the open unit disk. First derivatives are the one-variable multilinear maps `iteratedFDeriv ℝ 1 v z`. Neither openness of $O$ nor $J^2=-1$ is assumed.
-- source:
--   Standard (smoothness of the nonlinear Cauchy-Riemann operator between Sobolev spaces); cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, AMS, 2nd ed., Section 3.1 and Appendix B

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- On the 2-jet of a map `v` smooth on the closed unit disk, the chart Cauchy–Riemann map is the
1-jet of a map `g` smooth on the closed unit disk, with `g z = chartDbarPoint Φ J (z, v z, Dv z)` on the
open disk. -/
theorem exists_chartDbarMap_diskJet2_eq (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r, Φ q ∈ O) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ < r) :
    ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = chartDbarPoint Φ J (z, v z, iteratedFDeriv ℝ 1 v z)) ∧
      chartDbarMap Φ J (diskJet2 v) = diskJet1 g := by
  sorry

end FiniteEnergyPlane
