-- Prove2me | Theorems.hex_4f.hex_e9.Thm_GromovDistanceSNFCore_gromov_root_row
-- name    : GromovDistanceSNFCore.gromov_root_row
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:12.416528+00:00
-- url     : https://prove2.me/theorems/4fe91161-6b14-5ecf-acb8-780034e38d6c
-- title:
--   Gromov root row: 2. Root-row Gromov reduction identity: (d(v0, p(y)) + d(p(y), y)) - d(v0, p(y)) = d(p(y), y)
-- statement:
--   2. Root-row Gromov reduction identity: (d(v0, p(y)) + d(p(y), y)) - d(v0, p(y)) = d(p(y), y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.gromov_root_row` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L23-L26

theorem GromovDistanceSNFCore.gromov_root_row (a c : Int) :
    (a + c) - a = c := by sorry
