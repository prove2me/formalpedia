-- Prove2me | Theorems.hex_54.hex_a1.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_readout_q684
-- name    : OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:50:49.711536+00:00
-- url     : https://prove2.me/theorems/54a10fd9-fdbc-5b1d-87c6-41e5786e6a0c
-- title:
--   OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.FixedCandidate.readout` of [lean/OAI/Computability/NearSquareRoot/FixedCandidateReadout.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/FixedCandidateReadout.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.FixedCandidate`, with `open IntegerMultiplication Code Bits Brief DigitPacking FixedPoint`, `open ResidueFourier SynchronizedPadding`):
--
--   ```lean
--   theorem readout_q684 {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
--       (hv : ∀ i, ValidDirectory (addressBits (n i))) (x y : I → Word)
--       (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
--       (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i)
--       (layers : ∀ i,
--         let box := CoprimeBox.box (addressBits (n i))
--         letI := BoxFin.modulus_neZero (hv i)
--         letI : NeZero (boxVolume box) := ⟨Finset.prod_ne_zero_iff.mpr fun j _ => NeZero.ne (BoxFin.modulus box j)⟩
--         ∃ F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits (n i)),
--           F.Approximates (paddedIsometry _ _).toLinearIsometry ∧
--           J.Approximates (paddedIsometry _ _).symm.toLinearIsometry ∧
--           v i = scaledLayerRecords (hv i) F J (x i) (y i)) :
--       ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (x i)*bitValue (y i)) ∧
--         Space.BoundedTask n n
--           (fun i => send (tally (n i), List.ofFn (fun j => Dusk.mark (afterInverseCRT (hv i) (v i) j))))
--           (fun i => send (z i))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Dusk.Grain`, `OAI.Computability.IntegerMultiplication.Dusk.Pair` and `OAI.Computability.IntegerMultiplication.Dusk.mark` (definitions bundle `OAIQ684N000` of this split); `OAI.Computability.NearSquareRoot.BoxFin.modulus`, `OAI.Computability.NearSquareRoot.BoxFin.modulus_neZero`, `OAI.Computability.NearSquareRoot.BoxFin.padding`, `OAI.Computability.NearSquareRoot.BoxScale.width`, `OAI.Computability.NearSquareRoot.CoprimeBox.box` and `OAI.Computability.NearSquareRoot.ResidueFourier.PaddedBox` (definitions bundle `OAIQ684N001` of this split); `OAI.Computability.NearSquareRoot.DigitPacking.addressBits`, `OAI.Computability.NearSquareRoot.DigitPacking.capacity` and `OAI.Computability.NearSquareRoot.Space.BoundedTask` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.Record` (definitions bundle `OAIQ684N007` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.ValidDirectory` and `OAI.Computability.NearSquareRoot.FixedPoint.boxVolume` (definitions bundle `OAIQ684N008` of this split); `OAI.Computability.NearSquareRoot.ResidueFourier.paddedIsometry` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.ProductRecovery.Layers` and `OAI.Computability.NearSquareRoot.ProductRecovery.Layers.Approximates` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.afterInverseCRT` (definitions bundle `OAIQ684N020` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.scaledLayerRecords` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.bitValue` (the published bundle `Def_OAIIntMulTapeModel`); `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.instCodecUnit`, `OAI.Computability.IntegerMultiplication.Code.tally` and `OAI.Computability.IntegerMultiplication.Code.Codec` (the published bundle `Def_OAIQ684E000`); `OAI.Computability.NearSquareRoot.FixedPoint.componentBits` (the published bundle `Def_OAIQ684E002`).
--
--   **Used by.** The proofs of `OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684` and `OAI_Computability_NearSquareRoot_FixedCandidate_effective_largeTask_atArena_q684` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/FixedCandidateReadout.lean (declaration OAI.Computability.NearSquareRoot.FixedCandidate.readout)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits Brief DigitPacking FixedPoint
open ResidueFourier SynchronizedPadding

noncomputable section

theorem readout_q684 {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i))) (x y : I → Word)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i)
    (layers : ∀ i,
      let box := CoprimeBox.box (addressBits (n i))
      letI := BoxFin.modulus_neZero (hv i)
      letI : NeZero (boxVolume box) := ⟨Finset.prod_ne_zero_iff.mpr fun j _ => NeZero.ne (BoxFin.modulus box j)⟩
      ∃ F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits (n i)),
        F.Approximates (paddedIsometry _ _).toLinearIsometry ∧
        J.Approximates (paddedIsometry _ _).symm.toLinearIsometry ∧
        v i = scaledLayerRecords (hv i) F J (x i) (y i)) :
    ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (x i)*bitValue (y i)) ∧
      Space.BoundedTask n n
        (fun i => send (tally (n i), List.ofFn (fun j => Dusk.mark (afterInverseCRT (hv i) (v i) j))))
        (fun i => send (z i)) := by
  sorry

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end
