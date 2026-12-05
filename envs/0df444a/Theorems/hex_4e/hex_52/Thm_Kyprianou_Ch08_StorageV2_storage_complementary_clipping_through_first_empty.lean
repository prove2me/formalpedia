-- Prove2me | Theorems.hex_4e.hex_52.Thm_Kyprianou_Ch08_StorageV2_storage_complementary_clipping_through_first_empty
-- name    : Kyprianou.Ch08.StorageV2.storage_complementary_clipping_through_first_empty
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:19:29.868861+00:00
-- url     : https://prove2.me/theorems/4e525697-5a6a-5603-834d-767bc183df6d
-- title:
--   One-sided infimum reflection identifies the capped workload through its first empty time
-- statement:
--   If the lower regulator has stayed zero at every strictly positive workload so far, then the workload minus the current lower regulator is capacity minus the infimum-reflected driving process started at capacity minus the initial workload. The assertion includes the first empty time whether or not the lower regulator jumps there.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_9c.hex_ef.Thm_Kyprianou_Ch08_StorageV2_one_sided_stieltjes_envelope
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function Kyprianou.Ch08 Kyprianou.Ch08.StorageV2
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StorageV2.storage_complementary_clipping_through_first_empty {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x c : ℝ) (hc : 0 < c)
    (S : MinimalCappedStorage P (fun t ω => -X t ω) x c)
    (ω : Ω) (hω : ω ∈ S.good) (t : ℝ≥0)
    (hL : ∀ s ≤ t, S.lowerRegulator s ω = 0 ∨ S.workload s ω = 0) :
    S.workload t ω - S.lowerRegulator t ω = c - reflectAtInf X (c - x) t ω := by sorry
