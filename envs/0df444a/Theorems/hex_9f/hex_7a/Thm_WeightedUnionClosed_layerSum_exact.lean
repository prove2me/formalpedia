-- Prove2me | Theorems.hex_9f.hex_7a.Thm_WeightedUnionClosed_layerSum_exact
-- name    : WeightedUnionClosed.layerSum_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:38:53.174898+00:00
-- url     : https://prove2.me/theorems/9f7a0699-2478-5e23-ae19-8e14e436d57d
-- title:
--   Layer Sum exact: Theorem 1.2 (Exact Pointwise Choquet Layer-Cake Identity):
-- statement:
--   Theorem 1.2 (Exact Pointwise Choquet Layer-Cake Identity):
--       If `0 = prev < t_1 < ... < t_L` and `x ∈ {prev} ∪ levels`, then
--       `layerSum prev levels x = x - prev`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.layerSum_exact` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L112-L142

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.layerSum_exact (prev : Nat) (levels : List Nat) (x : Nat)
    (hc : StrictChain prev levels) (hx : x = prev ∨ x ∈ levels) :
    layerSum prev levels x = x - prev := by sorry
