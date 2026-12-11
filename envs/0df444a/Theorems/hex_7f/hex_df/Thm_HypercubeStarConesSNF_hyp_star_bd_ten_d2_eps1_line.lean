-- Prove2me | Theorems.hex_7f.hex_df.Thm_HypercubeStarConesSNF_hyp_star_bd_ten_d2_eps1_line
-- name    : HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps1_line
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:59.538368+00:00
-- url     : https://prove2.me/theorems/7fdf716e-f374-51c5-a054-d72c55790b5a
-- title:
--   Hyp star bd ten d2 eps1 line: Theorem 2.1(2a): At d=2, theta=1, eps=1, det B_Star(D, 1) = 4*(a-3)*(m-1), locking a=3 for ALL m >= 2
-- statement:
--   Theorem 2.1(2a): At d=2, theta=1, eps=1, det B_Star(D, 1) = 4*(a-3)*(m-1), locking a=3 for ALL m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps1_line` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L227-L253

theorem HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps1_line (a m : Nat) (_ha : 2 ≤ a) (hm : 2 ≤ m) :
    (8 * a * (m - 1) + 4 * (m - 1) = 4 * a * (m - 1) + 16 * (m - 1) ↔ a = 3) ∧
    (4 * (m - 1) * a = 12 * (m - 1) ↔ a = 3) := by sorry
