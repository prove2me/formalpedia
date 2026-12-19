-- Prove2me | Theorems.hex_ab.hex_1f.Thm_FiniteEnergyPlane_cylJet2_mem_cylW2p_of_memLp
-- name    : FiniteEnergyPlane.cylJet2_mem_cylW2p_of_memLp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:18:36.63824+00:00
-- url     : https://prove2.me/theorems/ab1f3cc1-36db-52da-a91f-f0d3d58073b2
-- title:
--   Smooth real-boundary sections with weighted $L^4$ 2-jet lie in the cylindrical $W^{2,4}$ space
-- statement:
--   Let $\Gamma_0\subset\mathbb C$ be a finite set and $w(z)=\prod_{p\in\Gamma_0}|z-p|$ the cylindrical weight of the definition `FiniteEnergyPlane_GraphChart`. Write $D$ for the open unit disk and $\mu$ for the measure $w^{-2}\,dA$ on $D$. Let $R>1$ and let $v:\mathbb C\to\mathbb C$ be smooth on $B_R\setminus\Gamma_0$ and real on the unit circle. If
--   $$v,\quad w\,Dv,\quad w^2D^2v\ \in L^4(\mu),$$
--   then the weighted 2-jet $(v,w\,Dv,w^2D^2v)$ lies in $W^{2,4}_{\Gamma_0}$, the closure of the weighted 2-jets of smooth maps that are real on the unit circle and vanish near $\Gamma_0$.
--
--   Role: identifies concrete sections over the punctured disk as elements of the Banach space on which the graph Cauchy–Riemann operator is defined. It is the second-order counterpart, with boundary condition, of `FiniteEnergyPlane.cylJet1_mem_cylW1p_of_memLp`.
--
--   **Formalization Note** The conclusion is `cylJet2 Γ₀ v ∈ cylW2p Γ₀`; the boundary condition is `∀ t, (v (ccwLoop 1 t)).im = 0`. $\mu$ is `cylDiskMeasure Γ₀`, $w$ is `cylWeight Γ₀`, and $D^kv$ is `iteratedFDeriv ℝ k v`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Smooth sections with weighted `L⁴` 2-jet lie in the cylindrical `W^{2,4}`.** If `v : ℂ → ℂ` is
smooth on `B_R \ Γ₀` for some `R > 1` and real on the unit circle, and if `v`, `cylWeight Γ₀ • Dv` and
`cylWeight Γ₀ ^ 2 • D²v` are in `L⁴` of `cylDiskMeasure Γ₀`, then the weighted 2-jet `cylJet2 Γ₀ v`
lies in `cylW2p Γ₀`. -/
theorem cylJet2_mem_cylW2p_of_memLp (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hreal : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀)) :
    cylJet2 Γ₀ v ∈ cylW2p Γ₀ := by
  sorry

end FiniteEnergyPlane
