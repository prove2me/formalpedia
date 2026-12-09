-- Prove2me | Theorems.hex_d0.hex_89.Thm_GromovDistanceSNFCore_odd_cycle_interior_odd
-- name    : GromovDistanceSNFCore.odd_cycle_interior_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:23.690526+00:00
-- url     : https://prove2.me/theorems/d089dc20-38d7-5bdf-964f-6542a8cee533
-- title:
--   Odd cycle interior odd: 4. Odd-cycle tridiagonal linear-system interior row identity:
-- statement:
--   4. Odd-cycle tridiagonal linear-system interior row identity:
--       (t - 1) + 2*(k + 1 - t) + t = 2*k + 1 for 1 <= t <= k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.odd_cycle_interior_odd` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L36-L40

theorem GromovDistanceSNFCore.odd_cycle_interior_odd (k t : Nat) (ht1 : 1 <= t) (htk : t <= k) :
    (t - 1) + 2 * (k + 1 - t) + t = 2 * k + 1 := by sorry
