-- Prove2me | Theorems.hex_89.hex_11.Thm_Convexity_sourceELpNorm_of_aestronglyMeasurable
-- name    : Convexity.sourceELpNorm_of_aestronglyMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:07.712683+00:00
-- url     : https://prove2.me/theorems/891187af-a131-4716-8398-1451faef8ea1
-- title:
--   Convexity: source ELp Norm of aestrongly Measurable
-- statement:
--   The source theorem `Convexity.sourceELpNorm_of_aestronglyMeasurable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean

import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem Convexity.sourceELpNorm_of_aestronglyMeasurable {α ε : Type*} [MeasurableSpace α]
    [ENorm ε] [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0∞} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    sourceELpNorm f p μ = MeasureTheory.eLpNorm f p μ := by sorry
