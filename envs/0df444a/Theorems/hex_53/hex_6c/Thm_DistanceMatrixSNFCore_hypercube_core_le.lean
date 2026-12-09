-- Prove2me | Theorems.hex_53.hex_6c.Thm_DistanceMatrixSNFCore_hypercube_core_le
-- name    : DistanceMatrixSNFCore.hypercube_core_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:02.958666+00:00
-- url     : https://prove2.me/theorems/536c356f-c25d-5a92-83b1-7066ac8dbfee
-- title:
--   Hypercube core le: 3. Hypercube Q_k core bound: 2^k >= k + 1 for all k >= 0
-- statement:
--   3. Hypercube Q_k core bound: 2^k >= k + 1 for all k >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.hypercube_core_le` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L36-L42

theorem DistanceMatrixSNFCore.hypercube_core_le : ∀ k : Nat, k + 1 ≤ 2 ^ k := by sorry
