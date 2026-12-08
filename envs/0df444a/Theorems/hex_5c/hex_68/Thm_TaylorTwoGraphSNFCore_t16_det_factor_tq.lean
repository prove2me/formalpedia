-- Prove2me | Theorems.hex_5c.hex_68.Thm_TaylorTwoGraphSNFCore_t16_det_factor_tq
-- name    : TaylorTwoGraphSNFCore.t16_det_factor_tq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T10:16:49.232878+00:00
-- url     : https://prove2.me/theorems/5c68454a-3f14-58a5-afe4-b383944afcca
-- title:
--   T16 det factor tq (ARR-2026-5SHVQ7F8K3876RQE)
-- statement:
--   Formalized theorem `TaylorTwoGraphSNFCore.t16_det_factor_tq` from **Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting** (`ARR-2026-5SHVQ7F8K3876RQE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TaylorTwoGraphSNFCore.lean` (`ARR-2026-5SHVQ7F8K3876RQE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting", AIRR.SCIENCE record ARR-2026-5SHVQ7F8K3876RQE, https://airr.science/papers/ARR-2026-5SHVQ7F8K3876RQE/ â€” src/lean/TaylorTwoGraphSNFCore.lean#L40-L48

theorem TaylorTwoGraphSNFCore.t16_det_factor_tq (q t : Int) (hq : q - 9 = 4 * t) :
    (q - 9) * (q - 9) = 16 * (t * t) := by sorry
