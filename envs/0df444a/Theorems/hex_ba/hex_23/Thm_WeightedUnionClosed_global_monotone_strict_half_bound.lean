-- Prove2me | Theorems.hex_ba.hex_23.Thm_WeightedUnionClosed_global_monotone_strict_half_bound
-- name    : WeightedUnionClosed.global_monotone_strict_half_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:39:13.466528+00:00
-- url     : https://prove2.me/theorems/ba230777-34a1-535f-ad95-d781c0299b35
-- title:
--   Global monotone strict half bound: Strict `> 1/2` strengthening when `w({x}) > 0 = w(∅)` (pair `0` has `wWithout 0 = 0 < wWith 0`)
-- statement:
--   Strict `> 1/2` strengthening when `w({x}) > 0 = w(∅)` (pair `0` has `wWithout 0 = 0 < wWith 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.global_monotone_strict_half_bound` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L534-L553

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.global_monotone_strict_half_bound (N : Nat) (hN : 0 < N) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i)
    (hstrict0 : wWithout 0 < wWith 0) :
    sumRange (fun i => wWithout i + wWith i) N < 2 * sumRange wWith N := by sorry
