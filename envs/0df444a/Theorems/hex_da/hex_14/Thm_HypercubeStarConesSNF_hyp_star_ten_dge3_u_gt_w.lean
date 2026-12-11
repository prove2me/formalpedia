-- Prove2me | Theorems.hex_da.hex_14.Thm_HypercubeStarConesSNF_hyp_star_ten_dge3_u_gt_w
-- name    : HypercubeStarConesSNF.hyp_star_ten_dge3_u_gt_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:18.302993+00:00
-- url     : https://prove2.me/theorems/da14dcb5-44be-5529-9bce-5b3e56442ef9
-- title:
--   Hyp star ten dge3 u gt w: Theorem 2.1(2c): For d >= 3, tensor distance collapses never occur globally: W < U
-- statement:
--   Theorem 2.1(2c): For d >= 3, tensor distance collapses never occur globally: W < U.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_ten_dge3_u_gt_w` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L327-L363

theorem HypercubeStarConesSNF.hyp_star_ten_dge3_u_gt_w (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    d * d * m - 4 < 2 ^ d * ((d - 1) * m - 1) := by sorry
