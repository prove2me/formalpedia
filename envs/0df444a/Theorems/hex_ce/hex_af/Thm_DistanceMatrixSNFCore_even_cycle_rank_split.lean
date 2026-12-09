-- Prove2me | Theorems.hex_ce.hex_af.Thm_DistanceMatrixSNFCore_even_cycle_rank_split
-- name    : DistanceMatrixSNFCore.even_cycle_rank_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:20.664178+00:00
-- url     : https://prove2.me/theorems/ceafbb76-2289-579f-82a6-4e241bd8a7b3
-- title:
--   Even cycle rank split: 6. Even-cycle isometric path collapse rank split: 2*s = (s + 1) + (s - 1)
-- statement:
--   6. Even-cycle isometric path collapse rank split: 2*s = (s + 1) + (s - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.even_cycle_rank_split` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L57-L60

theorem DistanceMatrixSNFCore.even_cycle_rank_split (s : Nat) (hs : s ≥ 1) :
    2 * s = (s + 1) + (s - 1) := by sorry
