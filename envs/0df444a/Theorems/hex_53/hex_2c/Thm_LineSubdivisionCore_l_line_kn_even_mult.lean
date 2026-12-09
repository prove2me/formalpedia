-- Prove2me | Theorems.hex_53.hex_2c.Thm_LineSubdivisionCore_l_line_kn_even_mult
-- name    : LineSubdivisionCore.l_line_kn_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:17.402354+00:00
-- url     : https://prove2.me/theorems/532cbb8e-a77c-5b20-b9b7-9a3f8ba9894f
-- title:
--   L line kn even mult (ARR-2026-1T7DSWQJW68BGRPG)
-- statement:
--   Formalized theorem `LineSubdivisionCore.l_line_kn_even_mult` from **Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signless Laplacian Laws for K_n and K_{d,d}, and Exact k-Subdivision Invariant-Factor Lifting** (`ARR-2026-1T7DSWQJW68BGRPG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L33-L35

theorem LineSubdivisionCore.l_line_kn_even_mult (n m : Nat) (hn : 6 ≤ n) (hm : 2 * n ≤ m) :
    (n - 2) + 2 + (m - 2 * n + 1) + (n - 2) + 1 = m := by sorry
