-- Prove2me | Theorems.hex_7b.hex_e0.Thm_LineSubdivisionCore_kn_edge_bound
-- name    : LineSubdivisionCore.kn_edge_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:04.90524+00:00
-- url     : https://prove2.me/theorems/7be0e3da-2b4a-5f0a-bf27-3ff4682f70d0
-- title:
--   Kn edge bound: 2. Complete graph K_n edge count m = n*(n-1)/2 satisfies 2*n <= m for n >= 5
-- statement:
--   2. Complete graph K_n edge count m = n*(n-1)/2 satisfies 2*n <= m for n >= 5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.kn_edge_bound` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L20-L26

theorem LineSubdivisionCore.kn_edge_bound (n : Nat) (hn : 5 ≤ n) :
    4 * n ≤ n * (n - 1) := by sorry
