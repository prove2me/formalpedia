-- Prove2me | Theorems.hex_71.hex_21.Thm_OAI_Combinatorics_Sunflower_exists_planar_point
-- name    : OAI.Combinatorics.Sunflower.exists_planar_point
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-01T20:09:11.572016+00:00
-- url     : https://prove2.me/theorems/71212f36-993b-5c3a-ad8b-3c5641f8a712
-- title:
--   Euclidean prices in the plane: one complex spectral point prices every shared bit by normalized mean width
-- statement:
--   The sunflower paper's cited input, in the form its proof applies. The paper (p. 7): "**Theorem 2.2** (Euclidean prices [19, Theorem 1.1 and Section 2]). *For any field and any finite set of distinct sites $S \subset \mathbb{R}^d$ with $D = \delta(S) > 0$, there is a spectral point on tensors on $S$ over that field for which* $w(P) = \frac{\delta(P)}{D}$ $(\varnothing \neq P \subseteq S)$." Here $\delta(P) = \sqrt{2\pi}\,\mathbb{E}\max_{x \in P}\langle G, x\rangle$ with $G \sim N(0, I_d)$, and $w(P) = h(G_P(2))$ is the price $\log_2 \varphi$ of one bit shared on $P$.
--
--   **The statement.** Let $I$ be a finite type with at least two elements and $x : I \to \mathbb{R}^2$ injective. Then there is a normalized spectral point $\varphi$ on the semiring `TensorClass I ℂ` of complex tensors with legs indexed by $I$, up to mutual restriction (sum by disjoint union of legs, product by pairs of legs; a point is a map to $[0,\infty)$ with $\varphi(0)=0$, $\varphi(1)=1$, additive, multiplicative and monotone under restriction), such that $0 < W(x(I))$ and, for every nonempty $S \subseteq I$,
--   $$\log_2 \varphi(D_S) = \frac{W(x(S))}{W(x(I))},$$
--   where $W$ is `meanWidth`, $\sqrt{2\pi}$ times the integral of the support function $\max_{p \in P}\langle u, p\rangle$ against the standard Gaussian on $\mathbb{R}^2$, and $D_S$ is `Raw.maskDiagonal ℂ S (Fin 2)`: the two-valued diagonal shared by the sites of $S$, with one-dimensional legs at the other sites.
--
--   **Formalization note.** This is Theorem 2.2 in the case the sunflower proof uses: dimension $d = 2$, the field $\mathbb{C}$, and the shared-bit tensors only. The positivity $D > 0$, a hypothesis in the paper, is part of the conclusion here; it follows from the injectivity of $x$ and $|I| \ge 2$.
--
--   **Status and route.** Published Open as the leaf of a reduction. OpenAI's Lean proof goes through OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane in SpectralBooks/EveryField.lean, with the modules BinaryJointConvexity and GridCubeExtension. Its import closure is about 7,200 modules, including the foreign packages Lemmata and FixedPointTheorems, and is not ported here. The proof of `OAI.Combinatorics.Sunflower.erdosRadoSunflower` imports this statement. The statement is OpenAI's, verbatim, from lean/OAI/Combinatorics/Sunflower/PlanarInput.lean at commit 3344da5.
-- source:
--   OpenAI, An exponential bound for sunflowers, OpenAI Math Release preprint, November 24, 2026 (result family 379), Theorem 2.2, p. 7, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf, citing OpenAI, Euclidean geometry in the asymptotic spectrum of tensors, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1 and Section 2, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/PlanarInput.lean (declaration OAI.Combinatorics.Sunflower.exists_planar_point); Apache License 2.0

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_af.hex_00.Def_OAIQ552S000

section

attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

theorem exists_planar_point {I : Type} [Fintype I] [Nontrivial I]
    (x : I ↪ EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop),
      0 < meanWidth (Finset.univ.map x) Finset.univ_nonempty.map ∧
      ∀ (S : Finset I) (hS : S.Nonempty),
        Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))) : ℝ) =
          meanWidth (S.map x) hS.map /
            meanWidth (Finset.univ.map x) Finset.univ_nonempty.map := by
  sorry

end Sunflower
end Combinatorics
end OAI
end
