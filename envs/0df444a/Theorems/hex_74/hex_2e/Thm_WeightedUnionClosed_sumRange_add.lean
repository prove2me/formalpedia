-- Prove2me | Theorems.hex_74.hex_2e.Thm_WeightedUnionClosed_sumRange_add
-- name    : WeightedUnionClosed.sumRange_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:38:38.323529+00:00
-- url     : https://prove2.me/theorems/742e5e41-6b95-5d43-8e69-788fd0c35427
-- title:
--   Sum Range add (ARR-2026-21G0J109ZB9CASZE)
-- statement:
--   Formalized theorem `WeightedUnionClosed.sumRange_add` from **Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition** (`ARR-2026-21G0J109ZB9CASZE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L507-L513

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.sumRange_add (f g : Nat → Nat) (m : Nat) :
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by sorry
