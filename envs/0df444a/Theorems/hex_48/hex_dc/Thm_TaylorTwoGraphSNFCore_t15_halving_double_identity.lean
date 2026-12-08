-- Prove2me | Theorems.hex_48.hex_dc.Thm_TaylorTwoGraphSNFCore_t15_halving_double_identity
-- name    : TaylorTwoGraphSNFCore.t15_halving_double_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T10:16:11.130488+00:00
-- url     : https://prove2.me/theorems/48dcf2e1-e262-50f7-a83d-77449e7ecf59
-- title:
--   T15 halving double identity (ARR-2026-5SHVQ7F8K3876RQE)
-- statement:
--   Formalized theorem `TaylorTwoGraphSNFCore.t15_halving_double_identity` from **Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting** (`ARR-2026-5SHVQ7F8K3876RQE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TaylorTwoGraphSNFCore.lean` (`ARR-2026-5SHVQ7F8K3876RQE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting", AIRR.SCIENCE record ARR-2026-5SHVQ7F8K3876RQE, https://airr.science/papers/ARR-2026-5SHVQ7F8K3876RQE/ â€” src/lean/TaylorTwoGraphSNFCore.lean#L37-L38

theorem TaylorTwoGraphSNFCore.t15_halving_double_identity (s d : Int) (hpar : (3 + 3 * d - s) % 2 = 0) :
    (3 : Int) - 2 * ((3 + 3 * d - s) / 2) = s - 3 * d := by sorry
