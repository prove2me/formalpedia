-- Prove2me | Theorems.hex_c0.hex_70.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsConservative_rationalPastFutureRestartKernel_map_finitePastDenseFuture_restrict
-- name    : MarkovProcess.SubMarkovKernelSemigroup.IsConservative.rationalPastFutureRestartKernel_map_finitePastDenseFuture_restrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T18:57:36.610259+00:00
-- url     : https://prove2.me/theorems/c070c725-1acf-4893-87b4-3ca591c7cde4
-- title:
--   MarkovProcess: rationalPastFutureRestartKernel_map_finitePastDenseFuture_restrict
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_86.hex_20.Def_MarkovProcess_V3H_Kernel_CompProdReindex_54ebfbc7
import Definitions.hex_d5.hex_1c.Def_MarkovProcess_V3H_Path_MixedFiniteMarginals_61bdbf42
import Definitions.hex_4d.hex_0a.Def_MarkovProcess_V3H_Restart_FinitePastRestart_281c4f1c
import Definitions.hex_9c.hex_57.Def_MarkovProcess_V3H_Restart_MixedPastFuture_e5e8ccdc
import Definitions.hex_12.hex_e2.Def_MarkovProcess_V3H_Restart_RationalRestart_9d6a4f09
import Definitions.hex_85.hex_94.Def_MarkovProcess_V3H_Restart_RationalRestrictedRestart_3bd46ae7
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.LocallyFinite

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The rational-time restart kernel and its joint law

This file merges the following former modules, one section each:

* `RationalJointKernel`: The rational past/future restart kernel
* `RationalRestartFiniteMarginals`: Finite marginals of the rational restart kernel
* `RationalJointLaw`: Rational-time joint restart law
-/

namespace MarkovProcess

section RationalJointKernel

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ContinuousPath

noncomputable section

variable {alpha : Type*} [MetricSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]











end
end ContinuousPath

end RationalJointKernel

section RationalRestartFiniteMarginals

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open scoped NNReal


noncomputable section

namespace MixedPastFuture









variable {alpha : Type*} [MetricSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]













end MixedPastFuture

namespace SubMarkovKernelSemigroup.IsConservative

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [StandardBorelSpace alpha] [Nonempty alpha]









end SubMarkovKernelSemigroup.IsConservative
end

end RationalRestartFiniteMarginals

section RationalJointLaw

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SubMarkovKernelSemigroup
namespace IsConservative

noncomputable section

variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [StandardBorelSpace alpha] [Nonempty alpha]



end
end IsConservative
end SubMarkovKernelSemigroup

end RationalJointLaw

end MarkovProcess


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
open MarkovProcess.SubMarkovKernelSemigroup.IsConservative
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# The rational-time restart kernel and its joint law

This file merges the following former modules, one section each:

* `RationalJointKernel`: The rational past/future restart kernel
* `RationalRestartFiniteMarginals`: Finite marginals of the rational restart kernel
* `RationalJointLaw`: Rational-time joint restart law
-/




open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open scoped NNReal





variable {alpha : Type*} [MetricSpace alpha] [CompleteSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha] [SecondCountableTopology alpha]
  [StandardBorelSpace alpha] [Nonempty alpha]







open MarkovProcess.SubMarkovKernelSemigroup.IsConservative in

theorem MarkovProcess.SubMarkovKernelSemigroup.IsConservative.rationalPastFutureRestartKernel_map_finitePastDenseFuture_restrict
    (P : SubMarkovKernelSemigroup alpha) (hP : P.IsConservative)
    (default : ContinuousPath alpha)
    (hK : ∀ x, ∃ p q gamma : ℝ, ∃ M : ℝ≥0,
      IsKolmogorovProcess (fun r omega ↦ omega r)
          (denseTimeTrajectory P hP DenseTime.enumeration
            DenseTime.castOrderEmbedding.toEmbedding x) p q M ∧
        0 < gamma ∧ gamma < (q - 1) / p)
    (S : DenseTime) (I : Finset (Set.Iic S ⊕ DenseTime)) :
    (ContinuousPath.rationalPastFutureRestartKernel
      (continuousPathTrajectory P hP default) S).map
        (I.restrict ∘ Kernel.finitePastDenseFuture) =
      ((finiteTimeKernel P (MixedPastFuture.cutPastOrderedPhysicalTimes S I)) ⊗ₖ
        (finiteTimeKernel P
          (MixedPastFuture.positiveFutureOrderedPhysicalTimes S I)).comap
            (splitPastTerminal (alpha := alpha)
              (m := MixedPastFuture.pastPredecessorCard S I))
            measurable_splitPastTerminal).map
        (MixedPastFuture.pullbackCutCoordinates S I ∘
          MixedPastFuture.orderedSplitToCutCoordinates S I) := by sorry
