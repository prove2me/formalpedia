-- Prove2me | Theorems.hex_a3.hex_14.Thm_LineSubdivisionCore_q_line_kn_odd_chain_1
-- name    : LineSubdivisionCore.q_line_kn_odd_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:43:52.333889+00:00
-- url     : https://prove2.me/theorems/a3149ecc-5c9f-5c98-b436-1798f3bf414d
-- title:
--   Q line kn odd chain 1: 6. Q(Line(K_n)) divisibility chains:
-- statement:
--   6. Q(Line(K_n)) divisibility chains:
--       odd n=2k+1: 4 | (2n-6) | (2n-6)*(3n-8) | (n-2)*(2n-6)*(3n-8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineSubdivisionCore.q_line_kn_odd_chain_1` from `src/lean/LineSubdivisionSNFCore.lean` (`ARR-2026-1T7DSWQJW68BGRPG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Incidence-Schur Duality for Line-Graph and k-Subdivision Smith Normal Forms: Exact Prime-Local Critical Group Isomorphisms, Complete Line-Graph Signle", AIRR.SCIENCE record ARR-2026-1T7DSWQJW68BGRPG, https://airr.science/papers/ARR-2026-1T7DSWQJW68BGRPG/ â€” src/lean/LineSubdivisionSNFCore.lean#L63-L68

theorem LineSubdivisionCore.q_line_kn_odd_chain_1 (k : Nat) (hk : 2 ≤ k) :
    4 ∣ (2 * (2 * k + 1) - 6) := by sorry
