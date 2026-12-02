-- Prove2me | Theorems.hex_ab.hex_fe.Thm_OAI_Geometry_Hirsch_capped
-- name    : OAI.Geometry.Hirsch.capped
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T20:47:31.717154+00:00
-- url     : https://prove2.me/theorems/abfe1ea2-b73c-5340-8420-cfbb744187a1
-- title:
--   OAI.Geometry.Hirsch.capped: the capped crossing construction (CapLemma) from OpenAI, Superpolynomial graph diameter of simple polytopes
-- statement:
--   A step of OpenAI's proof of Theorem 1.1 of *Superpolynomial graph diameter of simple polytopes* (OpenAI Math Release, November 24, 2026, result family 380), published as a statement of its own: the capped crossing construction (CapLemma). The statement and its proof are OpenAI's (openai/math, Apache License 2.0, [Main.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean) at commit 3344da5), ported to the current Mathlib.
--
--   For every degree $d\ge 2$ and every $\eta\in(0,1)$ there are a base $b\ge 2$ and a $\gamma>0$ such that, for all sufficiently large heights $h$ and every multiplicity $m\ge 1$, a seed polytope exists at scale $s=b^h$: a polytope with a regular facet system, dimension at most $s^{\eta}$, at most $m s^{1+\eta}$ facets, and an objective for which every pair of vertices with objective gap $1$ is at distance at least $m s^{d}$ in the graph allowing $\lfloor s^{\gamma}\rfloor$ face moves, and every pair has distance at least $m s^{d-1}\max(0,\,s\cdot\mathrm{gap}-8)$ in that graph. In Lean it is the proposition `CapLemma` of the definitions bundle, in the file Statements.lean.
--
--   Its definitions come from the definitions bundle of this split, which imports the published bundle `Def_OAIHirschPolytopes`. The final theorems of the split import it as a step.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 380; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean (declaration OAI.Geometry.Hirsch.capped)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_16.hex_f6.Def_OAIQ553HIB000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem capped : CapLemma := by
  sorry

end OAI.Geometry.Hirsch
end
end
