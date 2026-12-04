-- Prove2me | Theorems.hex_c1.hex_e2.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_SweepBank_command_priced_on_q684
-- name    : OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:41.062366+00:00
-- url     : https://prove2.me/theorems/c1e21d6c-2d68-5b01-9362-44d0d2f37f7b
-- title:
--   OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on` of [lean/OAI/Computability/NearSquareRoot/InterchangeROMRepairPhysicalSweepBankOpen.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMRepairPhysicalSweepBankOpen.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank`, with `open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip`, `open Physical (Positions Allowance Bank sweep directions)`, `open InterchangeSpectralFibre (lift)`):
--
--   ```lean
--   theorem command_priced_on_q684 [Fact (p+1).Prime]
--       (hm : 0 < m) (hb : 2 ≤ b) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ b)
--       (pay : Series E) (hw : pay.count ≤ w) (parent : Cmd) (env : Env) (child : Request b → Allowance)
--       (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s))
--       (hc : ∀ q ∈ emitted w pay half inv x y,
--         Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) (child q)) :
--       let h := send (header f P G S)
--       let rows := layout P G S a m b f
--       let C := rows.count*(w+1)+1
--       let k := price a m l s b p half inv
--       let qs := emitted w pay half inv x y
--       Run (parent::env) (command a m l s b p half inv) (packet h (packed rows pay x ++ packed rows pay y))
--         (packet h (packed rows pay (sweep (lift (directions inv (half:R))) x) ++
--           packed rows pay (sweep (lift (directions inv (half:R))) y)))
--         ⟨k.1*C+(qs.map fun q => (child q).time).sum,
--          k.2*C+(qs.map fun q => (child q).cap).foldr max 0,
--          k.2*C+(qs.map fun q => (child q).depth).foldr max 0⟩
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Adic.field`, `OAI.Computability.IntegerMultiplication.Strip.Series` and `OAI.Computability.IntegerMultiplication.Strip.Series.count` (definitions bundle `OAIQ684N000` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Bank` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.InterchangeSpectralFibre.lift` and `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Allowance` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.IntegerMultiplication.Loom.Job` (definitions bundle `OAIQ684N005` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMAddress.Header` and `OAI.Computability.NearSquareRoot.InterchangeROMAddress.header` (definitions bundle `OAIQ684N007` of this split); `OAI.Computability.NearSquareRoot.InterchangeROM.packet`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.sweep` and `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.Run` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.InterchangeAddress.Request` and `OAI.Computability.NearSquareRoot.InterchangeAddress.Request.job` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Positions`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.directions`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.emitted`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.packed` and `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.price` (definitions bundle `OAIQ684N021` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.layout` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.Prog`, `OAI.Computability.IntegerMultiplication.Code.Cmd`, `OAI.Computability.IntegerMultiplication.Code.Env`, `OAI.Computability.IntegerMultiplication.Code.Ltr`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.Tree`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.instCodecUnit`, `OAI.Computability.IntegerMultiplication.Code.Codec`, `OAI.Computability.IntegerMultiplication.Strip.Dims.Pin` and `OAI.Computability.IntegerMultiplication.Strip.Dims.Tape` (the published bundle `Def_OAIQ684E000`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMRepairPhysicalSweepBankOpen.lean (declaration OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank sweep directions)
open InterchangeSpectralFibre (lift)

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)

theorem command_priced_on_q684 [Fact (p+1).Prime]
    (hm : 0 < m) (hb : 2 ≤ b) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ b)
    (pay : Series E) (hw : pay.count ≤ w) (parent : Cmd) (env : Env) (child : Request b → Allowance)
    (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s))
    (hc : ∀ q ∈ emitted w pay half inv x y,
      Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) (child q)) :
    let h := send (header f P G S)
    let rows := layout P G S a m b f
    let C := rows.count*(w+1)+1
    let k := price a m l s b p half inv
    let qs := emitted w pay half inv x y
    Run (parent::env) (command a m l s b p half inv) (packet h (packed rows pay x ++ packed rows pay y))
      (packet h (packed rows pay (sweep (lift (directions inv (half:R))) x) ++
        packed rows pay (sweep (lift (directions inv (half:R))) y)))
      ⟨k.1*C+(qs.map fun q => (child q).time).sum,
       k.2*C+(qs.map fun q => (child q).cap).foldr max 0,
       k.2*C+(qs.map fun q => (child q).depth).foldr max 0⟩ := by
  sorry

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end
