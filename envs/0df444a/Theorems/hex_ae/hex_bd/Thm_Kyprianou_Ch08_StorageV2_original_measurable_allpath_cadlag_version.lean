-- Prove2me | Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
-- name    : Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:28:31.241593+00:00
-- url     : https://prove2.me/theorems/aebd123c-2534-5c8e-9e9c-948a9ed15b1a
-- title:
--   An original-space measurable version with all Lévy paths càdlàg
-- statement:
--   A real Lévy process has a version on the original probability space whose time coordinates are measurable, every path is càdlàg and starts from zero, and the version equals the given process at all times on a single probability-one event. No completeness or sign assumption is required.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal

theorem Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = X t ω) := by sorry
