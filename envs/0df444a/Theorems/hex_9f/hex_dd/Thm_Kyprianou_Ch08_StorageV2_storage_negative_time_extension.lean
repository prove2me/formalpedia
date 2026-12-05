-- Prove2me | Theorems.hex_9f.hex_dd.Thm_Kyprianou_Ch08_StorageV2_storage_negative_time_extension
-- name    : Kyprianou.Ch08.StorageV2.storage_negative_time_extension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:33.713892+00:00
-- url     : https://prove2.me/theorems/9fdd0e45-daf4-5a52-9b8c-34451ca9ee8d
-- title:
--   Capacity-band extension to negative times starts both regulators at zero
-- statement:
--   Extend the arrivals-minus-service input of an initially nonempty capped store to negative real times by its initial level. The extended path remains càdlàg, and both canonical Skorokhod regulators are zero through time zero if the initial level lies inside the band.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal Topology

theorem Kyprianou.Ch08.StorageV2.storage_negative_time_extension (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (hzero : X 0 = 0)
    (x c : ℝ) (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 0 < c) :
    let y := fun t : ℝ => x - X t.toNNReal
    PathHyp y c ∧ (∀ t ≤ 0, Lst y c t = 0 ∧ Rst y c t = 0) := by sorry
