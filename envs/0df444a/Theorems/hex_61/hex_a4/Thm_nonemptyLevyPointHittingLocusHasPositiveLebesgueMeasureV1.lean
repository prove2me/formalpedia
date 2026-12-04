-- Prove2me | Theorems.hex_61.hex_a4.Thm_nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
-- name    : nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:17:13.919366+00:00
-- url     : https://prove2.me/theorems/61a40d86-2441-5926-8359-0b3962e32cce
-- title:
--   nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
-- statement:
--   Automatically extracted helper theorem nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1 from oversized parent candidate a8b0665811fbad7d025fd2541ddc2e73c15176093fad9b82a710dcfdcf86dc0e.
-- source:
--   candidate-decomposition:f4e1092f-e753-558d-a4df-94303a38f9fb:a8b0665811fbad7d025fd2541ddc2e73c15176093fad9b82a710dcfdcf86dc0e

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Distributions.Exponential
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty →
      0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by sorry
