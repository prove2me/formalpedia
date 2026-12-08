-- Prove2me | Theorems.hex_9d.hex_88.Thm_FiniteEnergyPlane_chartDbarPoint_eq_dbarJ
-- name    : FiniteEnergyPlane.chartDbarPoint_eq_dbarJ
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:00:23.414479+00:00
-- url     : https://prove2.me/theorems/9d88e534-6797-5306-a6b4-fd8b86fd4446
-- title:
--   The chart Cauchy-Riemann expression at a 1-jet is dbar of the composed map
-- statement:
--   Let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$, $J:\mathbb{R}^4\to\mathrm{End}(\mathbb{R}^4)$, $w:\mathbb{C}\to\mathbb{R}^4$ and $z\in\mathbb{C}$. Suppose $w$ is differentiable at $z$ with derivative $P$ (a 1-multilinear map $\mathbb{C}\to\mathbb{R}^4$), and $\Phi$ is differentiable at $(z,w(z))$. Then the pointwise chart Cauchy–Riemann expression at $(z,w(z),P)$,
--   $$D_z\Phi(z,w(z))\,1+D_w\Phi(z,w(z))\,P(1)+J\big(\Phi(z,w(z))\big)\big(D_z\Phi(z,w(z))\,i+D_w\Phi(z,w(z))\,P(i)\big),$$
--   equals $\partial_s u(z)+J(u(z))\,\partial_t u(z)$ for $u(z')=\Phi(z',w(z'))$.
--
--   Role: identifies the chart operator of `FiniteEnergyPlane_DiskSobolevJets`, evaluated on an actual 1-jet, with the Cauchy–Riemann operator of the composed map.
--
--   **Formalization Note** The left side is `chartDbarPoint Φ J (z, w z, P)`; the right side is `JHolomorphic.dbarJ J (fun z' => Φ (z', w z')) z`. "$w$ has derivative $P$" is `HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P) z`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint` of the 0- and 1-jet of a map `w` (differentiable at `z`) is `∂̄_J` of
`z ↦ Φ (z, w z)`, when `Φ` is differentiable at `(z, w z)`. -/
theorem chartDbarPoint_eq_dbarJ (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ [×1]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P) z)
    (hΦ : DifferentiableAt ℝ Φ (z, w z)) :
    chartDbarPoint Φ J (z, w z, P) = JHolomorphic.dbarJ J (fun z' => Φ (z', w z')) z := by
  sorry

end FiniteEnergyPlane
