-- Prove2me | Theorems.hex_4e.hex_2b.Thm_Kyprianou_Ch08_StorageV2_post_contact_full_path_unique
-- name    : Kyprianou.Ch08.StorageV2.post_contact_full_path_unique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:18:54.897564+00:00
-- url     : https://prove2.me/theorems/4e2bdfaf-73a3-5558-9ff2-1366a71a89f9
-- title:
--   Post-contact makes both capped-storage regulators and workload unique
-- statement:
--   At positive capacity, any two minimally regulated capped stores sharing their initial level and input agree at every time on each path that is good for both stores, including both regulators.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_3a.hex_d1.Thm_Kyprianou_Ch08_StorageV2_post_contact_workload_unique
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StorageV2.post_contact_full_path_unique {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ) (hc : 0 < capacity)
    (S T : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hS : ω ∈ S.good) (hT : ω ∈ T.good) (t : ℝ≥0) :
    S.workload t ω = T.workload t ω ∧
    S.lowerRegulator t ω = T.lowerRegulator t ω ∧
    S.upperRegulator t ω = T.upperRegulator t ω := by sorry
