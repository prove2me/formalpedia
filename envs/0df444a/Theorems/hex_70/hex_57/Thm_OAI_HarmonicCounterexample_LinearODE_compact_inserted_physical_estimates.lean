-- Prove2me | Theorems.hex_70.hex_57.Thm_OAI_HarmonicCounterexample_LinearODE_compact_inserted_physical_estimates
-- name    : OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:01.680929+00:00
-- url     : https://prove2.me/theorems/70577cb8-9836-539a-8290-b913ff341569
-- title:
--   OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates: intermediate lemma from OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates` of [lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.HarmonicCounterexample.LinearODE`, with `open Set HarmonicCounterexample.FiniteControl.SmoothWord`, `open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius`):
--
--   ```lean
--   theorem compact_inserted_physical_estimates (basis : OrthonormalBasis ι ℝ E)
--       {K : Set H} (hK : IsCompact K)
--       (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
--       (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
--       (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
--       (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 < γ)
--       (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
--       (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
--       (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
--       (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
--       ∃ T₀ Z C : ℝ,1 ≤ T₀ ∧ 0 ≤ Z ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
--         ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ),
--         ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
--         (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
--         (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
--         (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
--         0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
--         0 ≤ a → 0 ≤ δ → 0 ≤ ε →
--         (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
--         (∀ t ∈ Icc a (a+T),γ ≤ b t) →
--         ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
--         ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
--         let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
--         let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
--         let X := fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)
--         ∀ x ∈ K,∀ h : H,‖h‖ ≤ 1 →
--         let Q := fun t => orthogonalMatrix basis
--           (scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (t-a) • (1:E →L[ℝ] E)+
--             T⁻¹ • unitPacketCoefficient (fun j => amps j x) X (T⁻¹*(t-a)))
--         let Qh := fun t => orthogonalMatrix basis
--           (T⁻¹ • unitPacketCoefficient (fun j => amps' j x h) X (T⁻¹*(t-a)))
--         (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖ ≤
--           (C+C/γ)*(δ+T⁻¹+ε)) ∧
--         (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖) ≤
--           2*C*(δ+T⁻¹+ε)/γ ∧
--         (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖ ≤
--           (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T)) ∧
--         (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖) ≤
--           C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2
--   ```
--
--   **Definitions.** The statement is written with `OAI.HarmonicCounterexample.LinearODE.bergerSlowGenerator`, `OAI.HarmonicCounterexample.LinearODE.block`, `OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_21`, `OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_21`, `OAI.HarmonicCounterexample.LinearODE.leftAction`, `OAI.HarmonicCounterexample.LinearODE.orthogonalMatrix`, `OAI.HarmonicCounterexample.LinearODE.scalarBaseline`, `OAI.HarmonicCounterexample.LinearODE.slope`, `OAI.HarmonicCounterexample.LinearODE.slopeJet`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.insertWord` and `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.unitPacketCoefficient` (definitions bundle `OAIQ534HG008` of this split).
--
--   **Used by.** The proof of `OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1` of this split imports it.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean (declaration OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates)

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008

section

attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_21
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_21
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_19_r188999_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_19
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_19_r188999_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_19
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_4_r188999_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_4_r188999_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
theorem compact_inserted_physical_estimates (basis : OrthonormalBasis ι ℝ E)
    {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ Z C : ℝ,1 ≤ T₀ ∧ 0 ≤ Z ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ),
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
      let X := fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)
      ∀ x ∈ K,∀ h : H,‖h‖ ≤ 1 →
      let Q := fun t => orthogonalMatrix basis
        (scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (t-a) • (1:E →L[ℝ] E)+
          T⁻¹ • unitPacketCoefficient (fun j => amps j x) X (T⁻¹*(t-a)))
      let Qh := fun t => orthogonalMatrix basis
        (T⁻¹ • unitPacketCoefficient (fun j => amps' j x h) X (T⁻¹*(t-a)))
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖ ≤
        (C+C/γ)*(δ+T⁻¹+ε)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖) ≤
        2*C*(δ+T⁻¹+ε)/γ ∧
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖ ≤
        (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖) ≤
        C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2 := by
  sorry

end HarmonicCounterexample.LinearODE

end

end OAI
end
