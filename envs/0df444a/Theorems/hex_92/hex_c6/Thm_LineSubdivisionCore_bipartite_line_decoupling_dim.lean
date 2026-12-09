-- Prove2me | Theorems.hex_92.hex_c6.Thm_LineSubdivisionCore_bipartite_line_decoupling_dim
-- name    : LineSubdivisionCore.bipartite_line_decoupling_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:42:59.174636+00:00
-- url     : https://prove2.me/theorems/92c67507-3493-59cb-894f-0a6bc5f342bd
-- title:
--   Bipartite line decoupling dim: 1. Bipartite regular line-graph decoupling multiplicity balance: (m - 2*(n-1)) + 2*(n-1) = m
-- statement:
--   1. Bipartite regular line-graph decoupling multiplicity balance: (m - 2*(n-1)) + 2*(n-1) = m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.bipartite_line_decoupling_dim` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L15-L18

theorem LineSubdivisionCore.bipartite_line_decoupling_dim (m n : Nat) (h : 2 * (n - 1) ≤ m) :
    (m - 2 * (n - 1)) + 2 * (n - 1) = m := by sorry
