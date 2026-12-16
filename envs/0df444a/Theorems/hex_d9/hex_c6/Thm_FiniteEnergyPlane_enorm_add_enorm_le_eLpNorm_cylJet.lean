-- Prove2me | Theorems.hex_d9.hex_c6.Thm_FiniteEnergyPlane_enorm_add_enorm_le_eLpNorm_cylJet
-- name    : FiniteEnergyPlane.enorm_add_enorm_le_eLpNorm_cylJet
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:40:43.726591+00:00
-- url     : https://prove2.me/theorems/d9c67f02-3220-5a59-ba8b-eea9e7519c10
-- title:
--   Pointwise bound by the cylindrical W^{2,4} norms on a punctured disk
-- statement:
--   Let $\Gamma_0$ be a finite subset of the open unit disk $D \subset \mathbb{C}$, let $w(z) = \prod_{p\in\Gamma_0}|z-p|$ be the cylindrical weight and $\mu$ the measure $w^{-2}\,dA$ on $D$ (definitions `FiniteEnergyPlane.cylWeight`, `FiniteEnergyPlane.cylDiskMeasure`). There is a constant $C \ge 0$ such that every map $v : \mathbb{C} \to \mathbb{C}$ that is $C^2$ on the punctured disk $D \setminus \Gamma_0$ satisfies, at every point $z \in D \setminus \Gamma_0$,
--   $$ |v(z)| + w(z)\,|Dv(z)| \;\le\; C\Big(\|v\|_{L^4(\mu)} + \|w\,Dv\|_{L^4(\mu)} + \|w^2 D^2 v\|_{L^4(\mu)}\Big). $$
--
--   This is the pointwise (sup-norm) bound for the cylindrical $W^{2,4}$ space of the punctured disk used by the graph Cauchy–Riemann operator of HWZ III, § 11: elements of that space have bounded continuous values and weighted first derivatives, uniformly up to the punctures and the boundary circle.
--
--   **Formalization Note.** Norms are extended norms `‖·‖ₑ` and `eLpNorm · 4 (cylDiskMeasure Γ₀)`; $Dv$ and $D^2v$ are `iteratedFDeriv ℝ 1 v` and `iteratedFDeriv ℝ 2 v`, weighted by `cylWeight Γ₀` and its square; $C$ enters through `ENNReal.ofReal`. Definitions are from `Definitions/Def_FiniteEnergyPlane_GraphChart.lean` (bec3fd19).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk, Sobolev embedding)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- **Pointwise bound by the cylindrical `W^{2,4}` norms.** For a finite set `Γ₀` of punctures in
the open unit disk there is `C ≥ 0` such that every map `v : ℂ → ℂ` that is `C²` on the punctured
open disk satisfies, at every point `z` of the punctured disk, with `w = cylWeight Γ₀` and the
measure `cylDiskMeasure Γ₀`,
`‖v z‖ + ‖w z • D v z‖ ≤ C (‖v‖_{L⁴} + ‖w • D v‖_{L⁴} + ‖w² • D² v‖_{L⁴})`. -/
theorem enorm_add_enorm_le_eLpNorm_cylJet (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 2 v (ball 0 1 \ (Γ₀ : Set ℂ)) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖v z‖ₑ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ≤ ENNReal.ofReal C *
          (eLpNorm v 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y) 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y) 4
              (cylDiskMeasure Γ₀)) := by
  sorry

end FiniteEnergyPlane
