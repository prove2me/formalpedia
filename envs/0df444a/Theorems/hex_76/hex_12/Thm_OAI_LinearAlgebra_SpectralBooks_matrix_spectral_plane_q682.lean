-- Prove2me | Theorems.hex_76.hex_12.Thm_OAI_LinearAlgebra_SpectralBooks_matrix_spectral_plane_q682
-- name    : OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_q682
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-02T15:20:31.917865+00:00
-- url     : https://prove2.me/theorems/7612b1dc-ac11-5405-8645-469da0c7e2e3
-- title:
--   Spectral plane (Euclidean-geometry bundle copy): one placement-price system on the Euclidean plane with jointly convex prices, over every field
-- statement:
--   The cited input of the sunflower paper's planar input, as OpenAI's Lean states it. The paper (p. 6): "**Theorem 2.1** (Spectral plane and copying). *Over an algebraically closed field $k$ of any characteristic there is an assignment of a real price $H(T;\mathbf{x})$ to each nonzero tensor $T$ with legs at any finite list of positions $\mathbf{x}$ in the Euclidean plane.*" Its property 3 reads: "*The price of a fixed tensor is jointly convex and positively homogeneous in its positions and invariant under simultaneous translation.*"
--
--   **The statement.** For every field $F$ there is a system $P$ of placement prices over $F$ on the Euclidean plane $\mathbb{R}^2$ (a `SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))`) such that for every finite index type $I$ and every tensor $T$ over $F$ with legs indexed by $I$ (a `SiteTensor.Raw I F`: a finite type of coordinates per leg and an array of coefficients), the price $\mathbf{x} \mapsto P.\mathrm{price}(T, \mathbf{x})$ is a convex function of the positions $\mathbf{x} : I \to \mathbb{R}^2$ on all of $(\mathbb{R}^2)^I$.
--
--   A placement-price system assigns a real price to every tensor $T$ and placement $\mathbf{x}$ of its legs, and its definition requires: the zero tensor costs $0$; a tensor with all legs at one point costs $0$; grouping legs by a map $\sigma$ and placing the groups agrees with placing the legs at the composite positions; the two-leg diagonal wire of dimension $2$ at $\mathbf{x}$ costs the distance between its two ends; moving the legs changes the price by at most $\sum_i |x_i - y_i| \log_2(\dim \text{leg } i)$; the distance between any two legs is at most the price of the binary diagonal on all legs; and for an injective placement of at least two legs there is a normalized point $\varphi$ of the asymptotic spectrum of tensors on $I$ with $P.\mathrm{price}(T,\mathbf{x}) = P.\mathrm{price}(D,\mathbf{x}) \cdot \log_2 \varphi(T)$ for every nonzero $T$, where $D$ is the binary diagonal.
--
--   **Formalization note.** The statement is OpenAI's, verbatim. It asks for the price system over every field $F$, not only an algebraically closed one, and records of property 3 only the joint convexity; the remaining properties of Theorem 2.1 that the lower bound uses are fields of the price system.
--
--   **Relation to the published statement OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane.** The text is identical to that published statement (1a813a8c), written over the definitions bundle of the sunflower split (`Def_OAIQ552S000`, `Def_OAIQ682SF000`). No Lean file can import both that statement's bundle Def_OAIQ556S000 and the bundle `Def_OAIQ552S000` that `OAI.Combinatorics.Sunflower.exists_planar_point` imports (they declare 165 names in common), so the reduction of `exists_planar_point` needs this copy.
--
--   **Status and route.** Published Open as a leaf of a reduction. OpenAI's Lean proof derives it from OAI.LinearAlgebra.SpectralBooks.nonTreeWireMetric_every_field by exists_jointly_convex_spectral_plane; the non-tree witness comes from the companion border-stretch theorem of OAI.Computability.BorderVNP (ProvedStretch.profile). Its import closure is about 7,200 modules, including the foreign package lemmata, and is not ported here. The carved proof of `OAI.Combinatorics.Sunflower.exists_planar_point` imports this statement.
-- source:
--   OpenAI, An exponential bound for sunflowers, OpenAI Math Release preprint, November 24, 2026 (result family 379), proof of Theorem 2.2 (via the Euclidean-geometry paper), citing the Fourier paper's Theorem 2.1 (The logarithmic exponent of finite Fourier transforms, p. 6) and OpenAI, Euclidean geometry in the asymptotic spectrum of tensors, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1 and Section 2; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean (declaration OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane, republished here as matrix_spectral_plane_q682); Apache License 2.0

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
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
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Definitions.hex_2f.hex_2e.Def_OAIQ682SF000

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem matrix_spectral_plane_q682 (F : Type*) [Field F] :
    ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T) := by
  sorry

end SpectralBooks
end LinearAlgebra
end OAI
end
