-- Prove2me | Theorems.hex_80.hex_66.Thm_FiniteEnergyPlane_graphDbarMap_cylJet2_eq_zero
-- name    : FiniteEnergyPlane.graphDbarMap_cylJet2_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:08:46.234056+00:00
-- url     : https://prove2.me/theorems/8066e555-fce9-5264-9726-b815ab74a9b7
-- title:
--   A section whose graph has zero fibre defect is a zero of the graph Cauchy--Riemann map
-- statement:
--   Let $\Gamma_0\subset\mathbb C$ be a finite set and $w(z)=\prod_{p\in\Gamma_0}|z-p|$ the cylindrical weight of the definition `FiniteEnergyPlane_GraphChart`. Write $D$ for the open unit disk and $\mu$ for the measure $w^{-2}\,dA$ on $D$. Let $\Phi:\mathbb C\times\mathbb C\to\mathbb R^4$ be any map and $\tilde J$ any field of real endomorphisms of $\mathbb R^4$. Let $G_{\Phi,\tilde J}(z,b,P)$ be the fibre defect of that definition, which measures the failure of the tangent plane of the graph of a section $v$ with $v(z)=b$, $Dv(z)=P$ to be invariant under $\Phi^*\tilde J$.
--
--   Let $v:\mathbb C\to\mathbb C$ be smooth on $\mathbb C\setminus\Gamma_0$ with $v,\ w\,Dv,\ w^2D^2v\in L^4(\mu)$, and suppose
--   $$G_{\Phi,\tilde J}(z,v(z),Dv(z))=0\qquad\text{for all }z\in D\setminus\Gamma_0 .$$
--   Then the graph Cauchy–Riemann map vanishes at the weighted 2-jet $(v,w\,Dv,w^2D^2v)$ of $v$.
--
--   Role: passes from a pointwise equation for a section to the operator between spaces of weighted jets, in the local description of punctured holomorphic disks (Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)). No regularity of $\Phi$ or $\tilde J$ is assumed.
--
--   **Formalization Note** The conclusion is `graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0`. $\mu$ is `cylDiskMeasure Γ₀`, $w$ is `cylWeight Γ₀`, and $D^kv$ is `iteratedFDeriv ℝ k v`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- **A section with vanishing fibre defect is a zero of the graph Cauchy–Riemann map.** Let
`v : ℂ → ℂ` be smooth off the finite set `Γ₀`, with weighted 2-jet in `L⁴` of `cylDiskMeasure Γ₀`. If
the fibre defect `graphDbarPoint Φ Jt (z, v z, Dv z)` vanishes at every point of the open unit disk
off `Γ₀`, then `graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0`. -/
theorem graphDbarMap_cylJet2_eq_zero (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀))
    (hG : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0) :
    graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0 := by
  sorry

end FiniteEnergyPlane
