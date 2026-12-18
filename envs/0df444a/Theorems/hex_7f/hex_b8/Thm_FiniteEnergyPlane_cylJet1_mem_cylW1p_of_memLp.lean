-- Prove2me | Theorems.hex_7f.hex_b8.Thm_FiniteEnergyPlane_cylJet1_mem_cylW1p_of_memLp
-- name    : FiniteEnergyPlane.cylJet1_mem_cylW1p_of_memLp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:24:41.394092+00:00
-- url     : https://prove2.me/theorems/7fb829b1-3507-5434-80ab-06b99e44e4df
-- title:
--   Smooth maps with weighted $L^4$ 1-jet over a punctured disk lie in the cylindrical $W^{1,4}$ space
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $w(z)=\prod_{\zeta\in\Gamma_0}|z-\zeta|$, and $\mu$ the measure $w^{-2}\,dA$ on the open unit disk $D$ (comparable to the cylindrical area $ds\,dt$ near each puncture). Let $W^{1,4}_{\mathrm{cyl}}$ be the closure, in $L^4(\mu)\times L^4(\mu)$, of the span of the weighted 1-jets $(g,\,w\,Dg)$ of smooth maps $g:\mathbb{C}\to\mathbb{C}$ vanishing near $\Gamma_0$.
--
--   Let $R>1$ and $g:\mathbb{C}\to\mathbb{C}$ be $C^\infty$ on $B_R(0)\setminus\Gamma_0$ with $g\in L^4(\mu)$ and $w\,Dg\in L^4(\mu)$. Then $(g,\,w\,Dg)\in W^{1,4}_{\mathrm{cyl}}$.
--
--   Role: membership criterion for the target space `cylW1p` of the graph Cauchy–Riemann operator of `FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk` (Hofer–Wysocki–Zehnder (1999), Theorem 1.15).
--
--   **Formalization Note** $\mu$ is `cylDiskMeasure Γ₀`, $w$ is `cylWeight Γ₀`, $Dg$ is `iteratedFDeriv ℝ 1 g`, the jet is `cylJet1 Γ₀ g` and the space is `cylW1p Γ₀` (definition `FiniteEnergyPlane_GraphChart`). No condition is imposed on the unit circle.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (weighted Sobolev spaces over the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- **Smooth maps with weighted `L⁴` 1-jet lie in the cylindrical `W^{1,4}`.** If `g : ℂ → ℂ` is
smooth on `B_R \ Γ₀` for some `R > 1`, and both `g` and `cylWeight Γ₀ • Dg` are in `L⁴` of
`cylDiskMeasure Γ₀`, then the weighted 1-jet `cylJet1 Γ₀ g` lies in `cylW1p Γ₀`. -/
theorem cylJet1_mem_cylW1p_of_memLp (Γ₀ : Finset ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (h0 : MemLp g 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀)) :
    cylJet1 Γ₀ g ∈ cylW1p Γ₀ := by
  sorry

end FiniteEnergyPlane
