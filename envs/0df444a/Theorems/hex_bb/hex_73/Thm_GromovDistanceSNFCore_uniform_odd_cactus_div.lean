-- Prove2me | Theorems.hex_bb.hex_73.Thm_GromovDistanceSNFCore_uniform_odd_cactus_div
-- name    : GromovDistanceSNFCore.uniform_odd_cactus_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:04:23.825258+00:00
-- url     : https://prove2.me/theorems/bb736f75-7e84-5079-9935-a8bd206cb357
-- title:
--   Uniform odd cactus div: 14. Uniform odd-cycle cactus divisibility: (2k + 1) | b * k * (k + 1) * (2k + 1)
-- statement:
--   14. Uniform odd-cycle cactus divisibility: (2k + 1) | b * k * (k + 1) * (2k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.uniform_odd_cactus_div` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L115-L118

theorem GromovDistanceSNFCore.uniform_odd_cactus_div (k b : Nat) :
    (2 * k + 1) ∣ b * k * (k + 1) * (2 * k + 1) := by sorry
