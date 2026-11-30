-- Prove2me | Theorems.hex_87.hex_d8.Thm_ProbabilityTheory_measurable_pair_of_measurable
-- name    : ProbabilityTheory.measurable_pair_of_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:59.351614+00:00
-- url     : https://prove2.me/theorems/87d8ed6e-6ce7-4efb-846f-ae44ad00c66a
-- title:
--   Probability Theory: measurable pair of measurable
-- statement:
--   The source theorem `ProbabilityTheory.measurable_pair_of_measurable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L54-L60

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/


open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

open ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}



variable [MeasurableSpace E] [BorelSpace E]

omit [PseudoEMetricSpace T] in
theorem ProbabilityTheory.measurable_pair_of_measurable [SecondCountableTopology E] (hX : ∀ s, Measurable (X s))
    (s t : T) :
    Measurable[_, borel (E × E)] (fun ω ↦ (X s ω, X t ω)) := by sorry
