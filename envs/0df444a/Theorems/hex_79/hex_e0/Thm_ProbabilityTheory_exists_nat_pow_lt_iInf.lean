-- Prove2me | Theorems.hex_79.hex_e0.Thm_ProbabilityTheory_exists_nat_pow_lt_iInf
-- name    : ProbabilityTheory.exists_nat_pow_lt_iInf
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T07:55:46.709543+00:00
-- url     : https://prove2.me/theorems/79e0ec49-9757-4841-9a89-db14cb04f794
-- title:
--   exists nat pow lt iInf
-- statement:
--   The source theorem `ProbabilityTheory.exists_nat_pow_lt_iInf` is extracted from `BrownianMotion.Continuity.IsKolmogorovProcess`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_fa.hex_e7.Def_BrownianMotion_Auxiliary_FiniteInf_F000
import Definitions.hex_f7.hex_f7.Def_BrownianMotion_Auxiliary_MeanInequalities_F000
import Definitions.hex_fd.hex_a3.Def_BrownianMotion_Continuity_Chaining_F001
import Definitions.hex_b5.hex_a7.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F001
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.CompleteLattice.Group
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

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

namespace ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

open Filter in
open scoped Topology in
theorem _root_.ProbabilityTheory.exists_nat_pow_lt_iInf (hJ : Metric.ediam J < ∞) (hJ_finite : J.Finite)
    (hJ_nonempty : J.Nonempty) :
    ∃ k : ℕ, Metric.ediam J * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by sorry
