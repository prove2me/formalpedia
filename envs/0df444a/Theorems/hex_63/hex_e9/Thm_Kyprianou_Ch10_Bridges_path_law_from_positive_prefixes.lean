-- Prove2me | Theorems.hex_63.hex_e9.Thm_Kyprianou_Ch10_Bridges_path_law_from_positive_prefixes
-- name    : Kyprianou.Ch10.Bridges.path_law_from_positive_prefixes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:43:01.236096+00:00
-- url     : https://prove2.me/theorems/63e995ef-88ee-52c6-9e83-cc9f0b3198fd
-- title:
--   Positive-time prefixes determine the full path probability law
-- statement:
--   Every cylinder depends on finitely many coordinates contained in a single positive-time prefix.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.path_law_from_positive_prefixes
    {V : Type*} [MeasurableSpace V]
    (P Q : Measure (ℝ≥0 → V)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (t : ℝ≥0), 0 < t →
      P.map (fun p (s : {s : ℝ≥0 // s ≤ t}) => p s.1) =
      Q.map (fun p (s : {s : ℝ≥0 // s ≤ t}) => p s.1)) :
    P = Q := by sorry
