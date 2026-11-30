-- Prove2me | Theorems.hex_74.hex_55.Thm_OAI_Yau_Target_sphere_eigen_interior_fourth_weak_derivatives
-- name    : OAI.Yau.Target.sphere_eigen_interior_fourth_weak_derivatives
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T00:33:11.973655+00:00
-- url     : https://prove2.me/theorems/74559617-6dd3-460f-8576-a8b82db7219d
-- title:
--   OAI.Yau.Target.sphere_eigen_interior_fourth_weak_derivatives: intermediate lemma from OpenAI, Power-law violations of Yau's nodal upper bound
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Yau.Target.yau_nodal_set_upper_bound_counterexample`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Power-law violations of Yau's nodal upper bound*, OpenAI Math Release, September 23, 2026, result family 350, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Yau.Target.sphere_eigen_interior_fourth_weak_derivatives` of [lean/OAI/Geometry/NodalSets/Spectral/SphereEigenInteriorH4.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/NodalSets/Spectral/SphereEigenInteriorH4.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Yau.Target`, with `open MeasureTheory Yau.Geometry Set`, `open scoped ContDiff`):
--
--   ```lean
--   theorem sphere_eigen_interior_fourth_weak_derivatives (d : SphereEnergyData) (p : Base)
--       (hrho : ContDiff ℝ ∞ (fun x ↦ d.density (sphereChartCoordMap p x)))
--       (mu : ℝ) (hmu : mu ≠ 0) :
--       ∃ C2 > 0, ∃ C3 > 0, ∃ C4 > 0, ∀ (f : SphereWeightedL2 d), sphereL2Resolvent d f=mu • f →
--         ∃ H : Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/2))),
--         ∃ J : Fin 4 → Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/4))),
--         ∃ L : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/8))),
--           (∑ a, ∑ k, ‖H a k‖^2) ≤ C2*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
--           (∀ a k psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
--             tsupport psi ⊆ Yau.realCenteredCube 4 (1/2) →
--             (∫ x in Yau.realCenteredCube 4 (1/2),
--               (sphereChartDerivativeMap d p a (sphereWeakSolution d f)) x*Yau.coordPartial psi x k) =
--               -(∫ x in Yau.realCenteredCube 4 (1/2), H a k x*psi x)) ∧
--           (∑ a, ∑ k, ∑ i, ‖J a k i‖^2) ≤ C3*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
--           (∀ a k i psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
--             tsupport psi ⊆ Yau.realCenteredCube 4 (1/4) →
--             IntegrableOn (fun x ↦ H a k x*Yau.coordPartial psi x i) (Yau.realCenteredCube 4 (1/4)) ∧
--             IntegrableOn (fun x ↦ J a k i x*psi x) (Yau.realCenteredCube 4 (1/4)) ∧
--             (∫ x in Yau.realCenteredCube 4 (1/4), H a k x*Yau.coordPartial psi x i) =
--               -(∫ x in Yau.realCenteredCube 4 (1/4), J a k i x*psi x)) ∧
--           (∑ a, ∑ k, ∑ l, ∑ i, ‖L a k l i‖^2) ≤ C4*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
--           ∀ a k l i psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
--             tsupport psi ⊆ Yau.realCenteredCube 4 (1/8) →
--             IntegrableOn (fun x ↦ J a k l x*Yau.coordPartial psi x i) (Yau.realCenteredCube 4 (1/8)) ∧
--             IntegrableOn (fun x ↦ L a k l i x*psi x) (Yau.realCenteredCube 4 (1/8)) ∧
--             (∫ x in Yau.realCenteredCube 4 (1/8), J a k l x*Yau.coordPartial psi x i) =
--               -(∫ x in Yau.realCenteredCube 4 (1/8), L a k l i x*psi x)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Yau.Coord` and `OAI.Yau.Jets.Coord` (definitions bundle `OAIQ237Ny000` of this split); `OAI.Yau.Geometry.realFinCube`, `OAI.Yau.Target.SphereChartCubeL2` and `OAI.Yau.Target.sphereWeightedL2Measurable` (definitions bundle `OAIQ237Ny001` of this split); `OAI.Yau.coordPartial`, `OAI.Yau.Target.SphereEnergyData`, `OAI.Yau.Target.SphereEnergyHilbert`, `OAI.Yau.Target.SphereEnergySmooth`, `OAI.Yau.Target.sphereChartCoordMap`, `OAI.Yau.Target.SphereEnergySmooth.instAddCommGroup`, `OAI.Yau.Target.SphereEnergySmooth.instInnerProductSpace`, `OAI.Yau.Target.SphereEnergySmooth.instModule` and `OAI.Yau.Target.SphereEnergySmooth.instNormedAddCommGroup` (definitions bundle `OAIQ237Ny002` of this split); `OAI.Yau.realCenteredCube` (definitions bundle `OAIQ237Ny003` of this split); `OAI.Yau.Target.SphereWeightedL2`, `OAI.Yau.Target.sphereChartDerivativeMap`, `OAI.Yau.Target.sphereL2Resolvent`, `OAI.Yau.Target.sphereWeakSolution` and `OAI.Yau.Target.sphereWeightedMeasure` (definitions bundle `OAIQ237Ny004` of this split); `OAI.Yau.Target.Base` (the published bundle `Def_YauCounterexample`).
--
--   **Used by.** The proof of `OAI.Yau.Target.sphere_eigen_all_finite_weak_jets` of this split imports it.
-- source:
--   OpenAI, Power-law violations of Yau's nodal upper bound, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 350; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Power-law-violations-of-Yaus-nodal-upper-bound-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/NodalSets/Spectral/SphereEigenInteriorH4.lean (declaration OAI.Yau.Target.sphere_eigen_interior_fourth_weak_derivatives)

import Mathlib
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Definitions.hex_10.hex_d2.Def_YauCounterexample
import Definitions.hex_1e.hex_1a.Def_OAIQ237Ny004

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Yau.Target
open MeasureTheory Yau.Geometry Set
open scoped ContDiff
noncomputable section

theorem sphere_eigen_interior_fourth_weak_derivatives (d : SphereEnergyData) (p : Base)
    (hrho : ContDiff ℝ ∞ (fun x ↦ d.density (sphereChartCoordMap p x)))
    (mu : ℝ) (hmu : mu ≠ 0) :
    ∃ C2 > 0, ∃ C3 > 0, ∃ C4 > 0, ∀ (f : SphereWeightedL2 d), sphereL2Resolvent d f=mu • f →
      ∃ H : Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/2))),
      ∃ J : Fin 4 → Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/4))),
      ∃ L : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict (Yau.realCenteredCube 4 (1/8))),
        (∑ a, ∑ k, ‖H a k‖^2) ≤ C2*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
        (∀ a k psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ Yau.realCenteredCube 4 (1/2) →
          (∫ x in Yau.realCenteredCube 4 (1/2),
            (sphereChartDerivativeMap d p a (sphereWeakSolution d f)) x*Yau.coordPartial psi x k) =
            -(∫ x in Yau.realCenteredCube 4 (1/2), H a k x*psi x)) ∧
        (∑ a, ∑ k, ∑ i, ‖J a k i‖^2) ≤ C3*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
        (∀ a k i psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ Yau.realCenteredCube 4 (1/4) →
          IntegrableOn (fun x ↦ H a k x*Yau.coordPartial psi x i) (Yau.realCenteredCube 4 (1/4)) ∧
          IntegrableOn (fun x ↦ J a k i x*psi x) (Yau.realCenteredCube 4 (1/4)) ∧
          (∫ x in Yau.realCenteredCube 4 (1/4), H a k x*Yau.coordPartial psi x i) =
            -(∫ x in Yau.realCenteredCube 4 (1/4), J a k i x*psi x)) ∧
        (∑ a, ∑ k, ∑ l, ∑ i, ‖L a k l i‖^2) ≤ C4*(‖f‖^2+‖sphereWeakSolution d f‖^2) ∧
        ∀ a k l i psi, ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ Yau.realCenteredCube 4 (1/8) →
          IntegrableOn (fun x ↦ J a k l x*Yau.coordPartial psi x i) (Yau.realCenteredCube 4 (1/8)) ∧
          IntegrableOn (fun x ↦ L a k l i x*psi x) (Yau.realCenteredCube 4 (1/8)) ∧
          (∫ x in Yau.realCenteredCube 4 (1/8), J a k l x*Yau.coordPartial psi x i) =
            -(∫ x in Yau.realCenteredCube 4 (1/8), L a k l i x*psi x) := by
  sorry

end
end Yau.Target

end OAI
end
