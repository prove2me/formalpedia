-- Prove2me | Theorems.hex_82.hex_02.Thm_OAI_FourierLLogL_Dyadic_gridProof
-- name    : OAI.FourierLLogL.Dyadic.gridProof
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:05.813165+00:00
-- url     : https://prove2.me/theorems/820232ae-9709-5bf6-8aaa-a839dd5a1f5a
-- title:
--   Finite dyadic estimate for all modulations (OpenAI, Fourier convergence in L log L, grid form of Proposition 6.1)
-- statement:
--   This is the finite dyadic estimate of OpenAI, *Almost-everywhere Fourier convergence in L log L* (OpenAI Math Release, September 23, 2026, result family 75, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0): the modulated delayed Haar estimate (Proposition 6.1) in the discrete form `OAI.FourierLLogL.Dyadic.GridBound` of OpenAI's Lean development, which is the source of both the statement and the proof. It is not the paper's wording: the interval is replaced by a finite grid, the signs $\epsilon_j$ and the frequency cutoff $Q$ are absent (the majorant dominates every grid frequency), and the stopping threshold is $(j+1)^3$.
--
--   **Setting.** For $M \in \mathbb N$ the grid is $\mathbb Z/2^M$, a point $x$ standing for $x/2^M \in [0,1)$; $\mathrm{E} f = 2^{-M}\sum_x f(x)$ (`expU`). A dyadic node $I = [k 2^{-n}, (k+1)2^{-n})$ with $k < 2^n$ has level $n$, and $\mathrm{avg}_I f$ is the average of $f$ over the grid points in $I$ (computed as $2^n \mathrm E(1_I f)$). Let $H_I$ be $+1$ on the left half of $I$, $-1$ on the right half and $0$ outside, and let $G_I$ take the values $+1, -1, -1, +1$ on the four quarters of $I$ and $0$ outside. For $F$ on the grid and a depth $J$,
--   $$S_J F(x) = \sum_{n<J} \sum_{k<2^n} G_I(x)\, \mathrm{avg}_I (H_I F), \qquad I = I_{n,k}$$
--   (`FinShift`). For $\rho \ge 0$ and $u$ in the grid the modulated function is $\rho_u(x) = \rho(x)\, e^{2\pi i u x / 2^M}$ (`finMod`). A point $x$ is good to depth $J$ at threshold $\lambda$ if $\mathrm{avg}_I\rho \le \lambda$ for every node $I$ of level $< J$ containing $x$ (`finGood`).
--
--   **Statement.** There is a constant $C \ge 0$ such that for all sufficiently large $j$, every $J$, and all sufficiently large $M$ (depending on $j$ and $J$): every $\rho : \mathbb Z/2^M \to [0,\infty)$ with $\mathrm E\rho \le 2$ and $\rho \le \exp(2^j)$ has a majorant $W \ge 0$ with $\mathrm E W \le C\, 2^j$ such that for every point $x$ that is good to depth $J$ at threshold $(j+1)^3$, and every frequency $u$,
--   $$|S_J \rho_u(x)| \le W(x).$$
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 75; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf, Proposition 6.1, p. 35; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/FourierLLogL/Assembly/Endpoint.lean (declaration OAI.FourierLLogL.Dyadic.gridProof)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_16.hex_00.Def_OAIQ535FL000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Node Real Period Compress.Params Thermal
open Procedure Procedure.Scene Procedure.Paths Procedure.Paths.Troupe Procedure.Paths.CastShow
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

theorem gridProof : GridBound := by
  sorry

end FourierLLogL.Dyadic

end OAI
end
end
