-- Prove2me | Theorems.hex_b4.hex_cd.Thm_GRHPack_eventually_primeError_le_rpow
-- name    : GRHPack.eventually_primeError_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T18:58:31.703383+00:00
-- url     : https://prove2.me/theorems/b4cda753-8d3f-5361-b053-5797e11de783
-- title:
--   The one-sided bound for the prime error R_{N₀}(x) ≤ x^{8ε − 1/2} (GRHPack)
-- statement:
--   **Statement.** Let $P$ be a parameter record (`GRHPack.Parameters`): natural numbers $N_0$ and $d$ with $18480 \mid N_0$, $d$ prime, $N_0 \mid 2(d+1)$ and $N_0 \nmid d+1$ (that is, $d \equiv N_0/2 - 1 \pmod{N_0}$; such a $d$ is $\equiv 7 \pmod 8$). Let $\varepsilon$ be a real number with $0 < \varepsilon/6$ and $\varepsilon < 1/100$. Then for all sufficiently large real $x$,
--   $$R_{N_0}(x) \le x^{8\varepsilon + 1/2 - 1},$$
--   where $R_M(x)$ is `GRHPack.primeError d M x` with $d = P.d$ and $M = P.N_0$, the real-power exponent being $8\varepsilon - 1/2$.
--
--   **The prime error.** For a prime $d$ and $M \ge 1$, put $\lambda(\nu) = \Lambda(\nu)\,(1 - (\nu/d))$ when $\nu \equiv 1 \pmod M$ and $\lambda(\nu) = 0$ otherwise, with $\Lambda$ von Mangoldt's function and $(\nu/d)$ the Legendre symbol (`lambdaClass`). Then
--   $$R_M(x) = \sum_{1 \le \nu \le \lfloor x\rfloor} \lambda(\nu)\Big(\frac1\nu - \frac1x\Big) - \frac{\log x}{\varphi(M)} - \operatorname{Re} D(1),$$
--   with $D(s) = \varphi(M)^{-1}\big(\sum_{\xi} (\tilde L'/\tilde L(s, \xi\cdot(\cdot/d)) - \tilde L'/\tilde L(s, \xi)) - 1\big)$, the sum over all Dirichlet characters $\xi$ mod $M$; $\tilde L(s,\chi)$ is `entireL`, equal to $L(s,\chi)$ for non-principal $\chi$ and to Mathlib's entire continuation of $(s-1)L(s,\chi)$ for the principal character, and $\xi\cdot(\cdot/d)$ is the character mod $Md$ (`quadTwist`). In Lean the two sums are `lambdaSum d M 0 x` and `lambdaSum d M 1 x`, the logarithmic derivative is Mathlib's `logDeriv` (which is $0$ where its argument vanishes), and $x^{r}$ is the real power `Real.rpow`. Only large $x$ matter here.
--
--   **Role.** This is the deep half of the compact GRH proof: with the analytic criterion `GRHPack.entireL_ne_zero_of_primeError_le` it gives the goal `GRH.dirichlet_zero_free_bound`. In the source it is deduced from the inequality (⋆) (`star_inequality`) and the existence of admissible data, which rest on the proof's Theorems A–C; later levels of this carve publish those steps.
--
--   Source: `eventually_primeError_le_rpow` in `grh-compact/src/New/Main.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L149) (Anthropic, Apache-2.0), stated exactly as there, in the port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHPack`. The proof is Levent Alpöge's, with Claude.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L149, lemma eventually_primeError_le_rpow (the one-sided bound) Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLean.eventually_primeError_le_rpow (87ce1f5d-723a-52bd-bf81-a8faaaa4f617).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Units.Hom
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
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_2d.hex_12.Def_GRHPackT001

set_option maxHeartbeats 4000000

namespace GRHPack
set_option maxSynthPendingDepth 3

open GRHPack

section Main
open _root_.DirichletCharacter _root_.Real _root_.GRHPack.Finset _root_.Finset _root_.Filter _root_.GRHPack.Parameters _root_.ZMod _root_.Module

lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  sorry

end Main

end GRHPack
