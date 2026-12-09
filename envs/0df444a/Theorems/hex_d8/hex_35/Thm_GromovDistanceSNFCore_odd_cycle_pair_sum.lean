-- Prove2me | Theorems.hex_d8.hex_35.Thm_GromovDistanceSNFCore_odd_cycle_pair_sum
-- name    : GromovDistanceSNFCore.odd_cycle_pair_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:42.396194+00:00
-- url     : https://prove2.me/theorems/d835fc53-190e-5eb1-8f05-d8f9b65c7fda
-- title:
--   Odd cycle pair sum: 7. Odd-cycle paired sum identity: each pair (k + 1 - t) + t = k + 1,
-- statement:
--   7. Odd-cycle paired sum identity: each pair (k + 1 - t) + t = k + 1,
--       so k pairs sum to k*(k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.odd_cycle_pair_sum` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L54-L58

theorem GromovDistanceSNFCore.odd_cycle_pair_sum (k t : Nat) (htk : t <= k) :
    (k + 1 - t) + t = k + 1 := by sorry
