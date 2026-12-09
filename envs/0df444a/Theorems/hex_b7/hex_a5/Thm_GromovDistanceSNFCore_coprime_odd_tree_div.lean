-- Prove2me | Theorems.hex_b7.hex_a5.Thm_GromovDistanceSNFCore_coprime_odd_tree_div
-- name    : GromovDistanceSNFCore.coprime_odd_tree_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:04:00.059332+00:00
-- url     : https://prove2.me/theorems/b7a5ed2b-c7a2-5444-b67e-31a12de49868
-- title:
--   Coprime odd tree div: 10. Pairwise-coprime odd weighted tree divisibility chain:
-- statement:
--   10. Pairwise-coprime odd weighted tree divisibility chain:
--       if g | S and g | P, then (2 * g) | (2 * (S / g) * P) (in multiplicative form:
--       write S = g * s0, P = g * p0 -> (2 * g) | (2 * s0 * (g * p0))).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.coprime_odd_tree_div` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L71-L82

theorem GromovDistanceSNFCore.coprime_odd_tree_div (g s0 p0 : Nat) :
    (2 * g) ∣ (2 * s0 * (g * p0)) := by sorry
