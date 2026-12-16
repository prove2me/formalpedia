-- Prove2me | Theorems.hex_57.hex_15.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9193_q842
-- name    : OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:54:49.809366+00:00
-- url     : https://prove2.me/theorems/57150ec3-ec87-5422-b567-330f4f539b12
-- title:
--   OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193` of [lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Fold`, with `open ABC Decoder Transport`, `open scoped Pointwise`, `open Real (log)`, `open BoxAux Hermite`):
--
--   ```lean
--   theorem ec83087_5791_1_9193_q842 :
--       ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → ∀ (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast t)) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) → Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_9079 p m ν ℓ) (ec83087_5791_1_1534 p) → False
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ABC.Effective.Params`, `OAI.NumberTheory.ABC.Scale.a`, `OAI.NumberTheory.ABC.Effective.Params.primes`, `OAI.NumberTheory.ABC.Effective.Params.σ` and `OAI.NumberTheory.ABC.Transport.Hermite.Fits` (definitions bundle `OAIQ842AE000` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt` (definitions bundle `OAIQ842AE001` of this split); `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_3738` (definitions bundle `OAIQ842AE012` of this split); `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8890` and `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9079` (definitions bundle `OAIQ842AE015` of this split); `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1534` (definitions bundle `OAIQ842AE020` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9284_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean (declaration OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193)

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_18.hex_73.Def_OAIQ842AE015

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
theorem ec83087_5791_1_9193_q842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → ∀ (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast t)) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) → Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_9079 p m ν ℓ) (ec83087_5791_1_1534 p) → False := by
  sorry

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end
