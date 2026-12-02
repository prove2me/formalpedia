-- Prove2me | Theorems.hex_bd.hex_53.Thm_OAI_DefocusingNLS_radialMatched_exists_stable_transfer_with_contour
-- name    : OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T06:46:01.277276+00:00
-- url     : https://prove2.me/theorems/bd53e38a-5e31-511b-b14a-0026c7e766d3
-- title:
--   OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedStableTransferContour.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedStableTransferContour.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS`, with `open Set Filter Topology`, `open scoped SchwartzMap ContDiff NNReal`, `open ProfileCertificate`):
--
--   ```lean
--   theorem radialMatched_exists_stable_transfer_with_contour (hRou : RectangleRouche) :
--       ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
--         (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
--           (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
--         (hz : radialMatchingMap n z = 0) →
--         ∀ (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ)),
--         (∀ y : E, 1 ≤ ‖y‖ → χ y = 0) → (∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) →
--         ∃ N : ℕ, ∃ hk10 : 10 < ((N + 1 : ℕ) : ℝ),
--           let hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
--           let a := radialShootingA n
--           let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
--           let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
--           let b := radialShootingB (profileMatchingParameter z)
--           let m := n + radialInnerShootingThreshold
--           let Qp := radialMatchedCartesian n z
--           let hQp := radialMatchedCartesian_contDiff n z hX hz
--           ∃ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
--             (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x = Qp x) ∧
--             ∃ P : (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)) →L[ℂ]
--                 (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)),
--               IsIdempotentElem P ∧ FiniteDimensional ℂ P.range ∧
--               ∃ hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
--                 ha ha1 hk m q t) P,
--               HasSymmetryRangeGenerator
--                 (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) P hcomm ∧
--               ∃ D δ : ℝ, 0 < δ ∧
--                 (∀ t : ℝ≥0, ∀ v, P v = 0 →
--                   ‖homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
--                     ha ha1 hk m q t v‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖v‖) ∧
--               ∃ Q : ℝ, ∃ hQ : 0 ≤ Q,
--                 ∃ hqb : ∀ L : Radius,
--                   ‖cutoffProfileCoefficient a (N + 1 : ℕ) ha1 hk χ hχ Qp hQp L‖ ≤ Q,
--                 ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
--                   ∀ (T : ℝ) (hT : 0 ≤ T), T₀ ≤ T → ∃ L₀ : ℝ,
--                     ∀ L : Radius, L₀ ≤ L.1 → ∀ f : FourierL2, ‖f‖ ≤ 1 →
--                       homogeneousStableCoordinates a (N + 1 : ℕ) ha ha1 hk P
--                         (homogeneousLocalizationCLM a (N + 1 : ℕ) L.1 ha ha1 hk L.2 χ f) = 0 →
--                       ‖expandingProfileTrajectory a b (N + 1 : ℕ) L.1 T ha ha1 hk L.2 hT m Q hQ
--                         (sampledCutoffProfilePath a (N + 1 : ℕ) L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
--                         (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f
--                         ⟨T, hT, le_rfl⟩‖ < β
--   ```
--
--   **Definitions.** The statement is written with `OAI.DefocusingNLS.HomogeneousY`, `OAI.DefocusingNLS.expandingProfileTrajectory`, `OAI.DefocusingNLS.expandingRadiusCurve` and `OAI.DefocusingNLS.homogeneousFourierMeasure` (definitions bundle `OAIQ533NLSB000` of this split); `OAI.DefocusingNLS.HasRadialExterior`, `OAI.DefocusingNLS.HasSymmetryRangeGenerator`, `OAI.DefocusingNLS.innerBoundaryRadius`, `OAI.DefocusingNLS.radialInnerShootingThreshold`, `OAI.DefocusingNLS.radialShootingA`, `OAI.DefocusingNLS.radialShootingB`, `OAI.DefocusingNLS.radialShootingM`, `OAI.DefocusingNLS.radialShootingNu`, `OAI.DefocusingNLS.ProfileCertificate.ProfileMatchingBall` and `OAI.DefocusingNLS.ProfileCertificate.profileMatchingParameter` (definitions bundle `OAIQ533NLSB001` of this split); `OAI.DefocusingNLS.RectangleRouche` (definitions bundle `OAIQ533NLSB002` of this split); `OAI.DefocusingNLS.cutoffProfileCoefficient`, `OAI.DefocusingNLS.homogeneousComplexLinearizedStep`, `OAI.DefocusingNLS.homogeneousLocalizationCLM`, `OAI.DefocusingNLS.homogeneousPhysicalCLM`, `OAI.DefocusingNLS.homogeneousStableCoordinates` and `OAI.DefocusingNLS.sampledCutoffProfilePath` (definitions bundle `OAIQ533NLSB004` of this split); `OAI.DefocusingNLS.radialMatchedCartesian` and `OAI.DefocusingNLS.radialShootingA_bounds` (definitions bundle `OAIQ533NLSB005` of this split); `OAI.DefocusingNLS.radialMatchingMap` (definitions bundle `OAIQ533NLSB007` of this split); `OAI.DefocusingNLS.radialMatchedCartesian_contDiff` (definitions bundle `OAIQ533NLSB010` of this split); `OAI.DefocusingNLS.FourierL2` and `OAI.DefocusingNLS.frequencyLattice` (the published bundle `Def_DefocusingNLSTorus`).
--
--   **Used by.** The proof of `OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits` of this split imports it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedStableTransferContour.lean (declaration OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

section

attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Set Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] homogeneousComplexLinearizedStep homogeneousStableCoordinates
  expandingProfileTrajectory

theorem radialMatched_exists_stable_transfer_with_contour (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) →
      ∀ (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ)),
      (∀ y : E, 1 ≤ ‖y‖ → χ y = 0) → (∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) →
      ∃ N : ℕ, ∃ hk10 : 10 < ((N + 1 : ℕ) : ℝ),
        let hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
        let a := radialShootingA n
        let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
        let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
        let b := radialShootingB (profileMatchingParameter z)
        let m := n + radialInnerShootingThreshold
        let Qp := radialMatchedCartesian n z
        let hQp := radialMatchedCartesian_contDiff n z hX hz
        ∃ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
          (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x = Qp x) ∧
          ∃ P : (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)) →L[ℂ]
              (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)),
            IsIdempotentElem P ∧ FiniteDimensional ℂ P.range ∧
            ∃ hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
              ha ha1 hk m q t) P,
            HasSymmetryRangeGenerator
              (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) P hcomm ∧
            ∃ D δ : ℝ, 0 < δ ∧
              (∀ t : ℝ≥0, ∀ v, P v = 0 →
                ‖homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ)
                  ha ha1 hk m q t v‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖v‖) ∧
            ∃ Q : ℝ, ∃ hQ : 0 ≤ Q,
              ∃ hqb : ∀ L : Radius,
                ‖cutoffProfileCoefficient a (N + 1 : ℕ) ha1 hk χ hχ Qp hQp L‖ ≤ Q,
              ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
                ∀ (T : ℝ) (hT : 0 ≤ T), T₀ ≤ T → ∃ L₀ : ℝ,
                  ∀ L : Radius, L₀ ≤ L.1 → ∀ f : FourierL2, ‖f‖ ≤ 1 →
                    homogeneousStableCoordinates a (N + 1 : ℕ) ha ha1 hk P
                      (homogeneousLocalizationCLM a (N + 1 : ℕ) L.1 ha ha1 hk L.2 χ f) = 0 →
                    ‖expandingProfileTrajectory a b (N + 1 : ℕ) L.1 T ha ha1 hk L.2 hT m Q hQ
                      (sampledCutoffProfilePath a (N + 1 : ℕ) L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
                      (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f
                      ⟨T, hT, le_rfl⟩‖ < β := by
  sorry

end DefocusingNLS

end OAI
end
