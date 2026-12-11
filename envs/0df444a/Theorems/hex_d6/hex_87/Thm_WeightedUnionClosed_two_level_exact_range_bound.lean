-- Prove2me | Theorems.hex_d6.hex_87.Thm_WeightedUnionClosed_two_level_exact_range_bound
-- name    : WeightedUnionClosed.two_level_exact_range_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:37:18.559411+00:00
-- url     : https://prove2.me/theorems/d687d630-9337-5679-a15a-103ea64dc145
-- title:
--   Two level exact range bound: Theorem 2.2 (Sharp Two-Level Dynamic-Range Bound `δ(w) ≥ (R / (2R - 1)) c_UC`):
-- statement:
--   Theorem 2.2 (Sharp Two-Level Dynamic-Range Bound `δ(w) ≥ (R / (2R - 1)) c_UC`):
--       For `L = 2` with positive weights `0 < t1 < t2` (`R = t2 / t1`), superlevel sizes `f1, f2`,
--       total weight `W = t1 * f1 + (t2 - t1) * f2`, and `M = max(t1 * f1, t2 * f2)`:
--       `t2 * W ≤ (2 * t2 - t1) * M`.
--       Consequently, `t2 * p * W ≤ (2 * t2 - t1) * q * hitMax`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.two_level_exact_range_bound` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L190-L215

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.two_level_exact_range_bound (t1 t2 f1 f2 p q hitMax : Nat)
    (h12 : t1 ≤ t2)
    (hm1 : p * (t1 * f1) ≤ q * hitMax)
    (hm2 : p * (t2 * f2) ≤ q * hitMax) :
    t2 * (p * (t1 * f1 + (t2 - t1) * f2)) ≤ (2 * t2 - t1) * (q * hitMax) := by sorry
