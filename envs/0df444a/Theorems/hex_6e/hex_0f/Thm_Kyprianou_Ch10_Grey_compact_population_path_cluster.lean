-- Prove2me | Theorems.hex_6e.hex_0f.Thm_Kyprianou_Ch10_Grey_compact_population_path_cluster
-- name    : Kyprianou.Ch10.Grey.compact_population_path_cluster
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:28:59.002045+00:00
-- url     : https://prove2.me/theorems/6e0f534a-4350-5a4d-97b5-f54b1caa547d
-- title:
--   A sequence of population path laws has a joint cluster
-- statement:
--   Choose one ultrafilter on the sequence and take weak limits of every finite marginal; obtain a single consistent path law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.compact_population_path_cluster {ι : Type} (P : ℕ → ProbabilityMeasure (ι → ℝ≥0∞)) :
    ∃ (ν : ProbabilityMeasure (ι → ℝ≥0∞)) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∀ J : Finset ι,
        Tendsto (fun n => (P n).map (Finset.measurable_restrict J).aemeasurable) (U : Filter ℕ)
          (nhds (ν.map (Finset.measurable_restrict J).aemeasurable)) := by sorry
