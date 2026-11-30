-- Prove2me | Theorems.hex_61.hex_57.Thm_ProbabilityTheory_IsAEKolmogorovProcess_lintegral_sup_rpow_edist_eq_zero_u0027__p2m_fb59d0b77eb9
-- name    : ProbabilityTheory.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero_u0027__p2m_fb59d0b77eb9
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:17:05.794269+00:00
-- url     : https://prove2.me/theorems/6157238f-75bd-5471-b17f-4dd518fc8d27
-- title:
--   Probability Theory Is AEKolmogorov Process: lintegral sup rpow edist eq zero
-- statement:
--   The source theorem `ProbabilityTheory.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L85-L96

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

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

theorem ProbabilityTheory.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero_u0027__p2m_fb59d0b77eb9 (hX : IsAEKolmogorovProcess X P p q M)
    {J : Set T} (hJ : J.Countable) {δ : ℝ≥0∞}
    (h : ∀ (s : J) (t : { t : J // edist s t ≤ δ }), edist s t = 0) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0 := by sorry
