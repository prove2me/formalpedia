-- Prove2me | Theorems.hex_87.hex_47.Thm_MeasureTheory_uniformIntegrable_iff_u0027__p2m_2e867359b637
-- name    : MeasureTheory.uniformIntegrable_iff_u0027__p2m_2e867359b637
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:10.933072+00:00
-- url     : https://prove2.me/theorems/87471981-f728-5d07-931f-821c09fd6352
-- title:
--   Measure Theory: uniform Integrable iff
-- statement:
--   The source theorem `MeasureTheory.uniformIntegrable_iff'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L33-L54

import Definitions.hex_8f.hex_74.Def_BrownianMotion_StochasticIntegral_UniformIntegrable_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem MeasureTheory.uniformIntegrable_iff_u0027__p2m_2e867359b637 [IsFiniteMeasure μ] [NormedAddCommGroup E] {X : κ → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    UniformIntegrable X p μ ↔
      (∀ i, AEStronglyMeasurable (X i) μ) ∧
        ∀ ε > 0, ∃ C : ℝ≥0, ∀ i, eLpNorm ({x | C < ‖X i x‖₊}.indicator (X i)) p μ ≤ ε := by sorry
