-- Prove2me | Theorems.hex_b8.hex_53.Thm_ProbabilityTheory_finite_kolmogorov_chentsov_BM8fd8dc52
-- name    : ProbabilityTheory.finite_kolmogorov_chentsov_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:30:32.75545+00:00
-- url     : https://prove2.me/theorems/b853b849-470c-50c3-a637-a0096e0d227a
-- title:
--   Probability Theory: finite kolmogorov chentsov
-- statement:
--   The source theorem `ProbabilityTheory.finite_kolmogorov_chentsov` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L234-L359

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

theorem ProbabilityTheory.finite_kolmogorov_chentsov_BM8fd8dc52
    (hT : HasCoveringExponent U c d)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (T' : Set T) [hT' : Finite T'] (hT'U : T' ⊆ U) :
    ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P
      ≤ M * constL c d p q β := by sorry
