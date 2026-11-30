-- Prove2me | Theorems.hex_a6.hex_78.Thm_ProbabilityTheory_constL_lt_top_BM8fd8dc52
-- name    : ProbabilityTheory.constL_lt_top_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:18.440343+00:00
-- url     : https://prove2.me/theorems/a678017f-16a3-4cea-bb03-5263c105d7be
-- title:
--   Probability Theory: const L lt top
-- statement:
--   The source theorem `ProbabilityTheory.constL_lt_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L148-L232

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem ProbabilityTheory.constL_lt_top_BM8fd8dc52
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hp_pos : 0 < p) (hdq_lt : d < q) (hβ_lt : β < (q - d) / p) :
    constL c d p q β < ∞ := by sorry
