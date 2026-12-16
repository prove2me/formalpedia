-- Prove2me | Theorems.hex_d1.hex_4a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_24117_s841
-- name    : OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T12:26:22.204948+00:00
-- url     : https://prove2.me/theorems/d14a532e-8502-5eec-89f3-e45caf72bf5c
-- title:
--   OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117` of [lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.LoopD.Engine`, with `open Mobile PolyAction MixedTate.Kalman Filter`):
--
--   ```lean
--   theorem ec53842_1252_1_24117_s841 :
--       ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Transcendence.LoopD.Engine.regCost (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι d (@Finite.of_fintype ι ec_h0)) (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (@OAI.NumberTheory.Transcendence.LoopD.Engine.actionCost (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι d (@Finite.of_fintype ι ec_h0)) s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.LoopD.ampU s B) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))) (OAI.NumberTheory.Transcendence.Mobile.Config.rankRatio (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.LoopD.ampU s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @OAI.NumberTheory.Transcendence.LoopD.Engine.Bounds ι ec_h0 C c d s p B
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.PolyAction.Mon` and `OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite` (definitions bundle `OAIQ841OZ000` of this split); `OAI.NumberTheory.Transcendence.LoopD.ampFrame`, `OAI.NumberTheory.Transcendence.LoopD.ampU`, `OAI.NumberTheory.Transcendence.LoopD.hcap`, `OAI.NumberTheory.Transcendence.LoopD.Engine.actionCost`, `OAI.NumberTheory.Transcendence.LoopD.Engine.cost`, `OAI.NumberTheory.Transcendence.LoopD.Engine.jets`, `OAI.NumberTheory.Transcendence.LoopD.Engine.large`, `OAI.NumberTheory.Transcendence.LoopD.Engine.small`, `OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet` and `OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At` (definitions bundle `OAIQ841OZ001` of this split); `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1814`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_261`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_278`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_46`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_513`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_533`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_576` and `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_825` (definitions bundle `OAIQ841OZ002` of this split); `OAI.NumberTheory.Transcendence.LoopD.cfg`, `OAI.NumberTheory.Transcendence.LoopD.Engine.Bounds`, `OAI.NumberTheory.Transcendence.LoopD.Engine.regCost`, `OAI.NumberTheory.Transcendence.Mobile.Config.frameBound`, `OAI.NumberTheory.Transcendence.Mobile.Config.rankRatio` and `OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec` (definitions bundle `OAIQ841OZ004` of this split); `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11686` (definitions bundle `OAIQ841OZ011` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24118_s841` of this split imports it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean (declaration OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117)

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

theorem ec53842_1252_1_24117_s841 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Transcendence.LoopD.Engine.regCost (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι d (@Finite.of_fintype ι ec_h0)) (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (@OAI.NumberTheory.Transcendence.LoopD.Engine.actionCost (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite ι d (@Finite.of_fintype ι ec_h0)) s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.LoopD.ampU s B) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))) (OAI.NumberTheory.Transcendence.Mobile.Config.rankRatio (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.LoopD.ampU s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @OAI.NumberTheory.Transcendence.LoopD.Engine.Bounds ι ec_h0 C c d s p B := by
  sorry

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end
