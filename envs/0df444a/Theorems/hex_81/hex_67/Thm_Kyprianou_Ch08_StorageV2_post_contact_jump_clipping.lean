-- Prove2me | Theorems.hex_81.hex_67.Thm_Kyprianou_Ch08_StorageV2_post_contact_jump_clipping
-- name    : Kyprianou.Ch08.StorageV2.post_contact_jump_clipping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:13:30.25576+00:00
-- url     : https://prove2.me/theorems/8167a5f3-5ac4-5d2b-9c30-00f3c2f9754f
-- title:
--   Post-contact forces the capped-storage jump clipping rule
-- statement:
--   At every nonnegative time on a good sample path of minimally regulated capped storage, the new workload is the current input plus the initial workload and the net left-limit regulator, clipped to the interval from zero to capacity. In particular, a regulator can jump only to enforce the corresponding boundary.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StorageV2.post_contact_jump_clipping {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ)
    (S : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hω : ω ∈ S.good) (t : ℝ≥0) :
    S.workload t ω = max 0 (min capacity
      (initial + input t ω +
        leftLim (fun u : ℝ => S.lowerRegulator u.toNNReal ω) (t : ℝ) -
        leftLim (fun u : ℝ => S.upperRegulator u.toNNReal ω) (t : ℝ))) := by sorry
