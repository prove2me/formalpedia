-- Prove2me | Theorems.hex_da.hex_a2.Thm_GRHPack_IsPolar_exists_window_sub_mul_le
-- name    : GRHPack.IsPolar.exists_window_sub_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T18:58:42.201688+00:00
-- url     : https://prove2.me/theorems/daa20ea8-6a69-5f75-8884-bdf4a407080b
-- title:
--   For polar E and E′, some u in [t, t²] has E(u) − X·E′(u) ≤ e^(−t), for every X in [0, e^t] and all large t (GRHPack)
-- statement:
--   **Statement.** Let $E, E' : \mathbb R \to \mathbb R$ and $r, r' : \mathbb C \to \mathbb C$ be functions such that $E$ is polar with residue function $r$ and $E'$ is polar with residue function $r'$ (`GRHPack.IsPolar`, in the bundle `Def_GRHPackT002`). Then there is a real $T$ such that for every real $t \ge T$ and every real $X$ with $0 \le X \le e^{t}$ there is a real $u$ with
--   $$t \le u \le t^2 \qquad\text{and}\qquad E(u) - X\,E'(u) \le e^{-t}.$$
--
--   Unfolded, `IsPolar E r` says: $E$ is Borel measurable, and there are a real $C$ and a function $\Phi : \mathbb C \to \mathbb C$, meromorphic on all of $\mathbb C$, with $|E(v)| \le C e^v$ for $v \ge 0$, $\Phi(s) = \int_0^\infty E(v) e^{(1-s)v}\,dv$ for $\operatorname{Re} s > 2$, $(s-1)\Phi(s)$ analytic on $\operatorname{Re} s \ge 1$, and $(z-\rho)\Phi(z) \to r(\rho)$ as $z \to \rho$, $z \ne \rho$, for every $\rho$ with $\operatorname{Re}\rho > 0$. The two functions get their own constants and continuations.
--
--   **Edge cases.** The threshold $T$ may depend on $E, E', r, r'$, and $u$ on $t$ and $X$. All the inequalities are non-strict, so $X = 0$, $X = e^t$, $u = t$ and $u = t^2$ are allowed; $t^2$ is $t \cdot t$. The conclusion is one-sided: only an upper bound for $E(u) - X E'(u)$ is asserted. The residue functions $r, r'$ enter only through the hypotheses.
--
--   **Role.** In the source's proof of `GRHPack.eventually_primeError_le_rpow` this is applied to $E(v) = R_{N_0}(e^v)$ and $E'(v) = R_1(e^v)$ (both polar by `GRHPack.isPolar_primeError`) at $t = 10^6 \log x$, with $X$ the ratio of the number of tops to the number of thick places: it moves the second scale $\log x_1$ of the admissible data to a point $u$ of the window where $R_{N_0} - X R_1 \le x^{-10^6}$. It takes the place of a pointwise prime number theorem in progressions. The source's docstring calls it "A good second scale in every long window"; it is proved from moment bounds for polar functions (`IsPolar.eventually_moment_le` in the same file).
--
--   Source: `IsPolar.exists_window_sub_mul_le` in `grh-compact/src/New/Endgame/OneSidedCriterion.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L73) (Anthropic, Apache-2.0), stated exactly as there, in the port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHPack`. The proof is Levent Alpöge's, with Claude.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L73, lemma IsPolar.exists_window_sub_mul_le (a good second scale in every long window) Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLean.IsPolar.exists_window_sub_mul_le (0a504b13-2f3c-529d-9cc0-c111a7668dc7).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_f5.hex_d2.Def_GRHPackT002

set_option maxHeartbeats 4000000

namespace GRHPack
set_option maxSynthPendingDepth 3

open GRHPack

open _root_.Complex _root_.Filter _root_.Nat _root_.Filter.Nat _root_.Real _root_.Set _root_.MeasureTheory _root_.Topology

lemma IsPolar.exists_window_sub_mul_le {E r E' r'} (h : IsPolar E r) (h' :
  IsPolar E' r') : ∀ᶠ t in atTop, ∀ X ∈ Icc 0
  t.exp, ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp := by
  sorry

end GRHPack
