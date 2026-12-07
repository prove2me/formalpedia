-- Prove2me | Theorems.hex_78.hex_88.Thm_Kyprianou_Ch10_Grey_compact_projective_population_law
-- name    : Kyprianou.Ch10.Grey.compact_projective_population_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:48:10.729501+00:00
-- url     : https://prove2.me/theorems/78881c1a-c40c-57cc-a1ac-473d6d26d053
-- title:
--   Consistent finite-dimensional mass laws extend to the canonical path product
-- statement:
--   Use compactness of Borel probability measures on the full compact Hausdorff product. The closed finite-marginal constraints form a directed family; finite-coordinate witnesses fill unobserved coordinates with zero. Push the resulting law to the usual product measurable space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.compact_projective_population_law {ι : Type} (P : ∀ J : Finset ι, ProbabilityMeasure (J → ℝ≥0∞))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ≥0∞)
      (fun J => (P J : Measure (J → ℝ≥0∞)))) :
    ∃ ν : Measure (ι → ℝ≥0∞), IsProbabilityMeasure ν ∧
      ∀ J : Finset ι, ν.map J.restrict = (P J : Measure (J → ℝ≥0∞)) := by sorry
