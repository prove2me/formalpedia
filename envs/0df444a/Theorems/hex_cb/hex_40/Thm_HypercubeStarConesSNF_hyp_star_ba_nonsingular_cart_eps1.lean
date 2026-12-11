-- Prove2me | Theorems.hex_cb.hex_40.Thm_HypercubeStarConesSNF_hyp_star_ba_nonsingular_cart_eps1
-- name    : HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:06.267019+00:00
-- url     : https://prove2.me/theorems/cb40ae2a-2223-5d26-841e-42d3a4430690
-- title:
--   Hyp star ba nonsingular cart eps1: Theorem 2.1(0c): Cartesian eps=1 adjacency quotient B_Star(A, 0) never vanishes globally
-- statement:
--   Theorem 2.1(0c): Cartesian eps=1 adjacency quotient B_Star(A, 0) never vanishes globally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps1` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L145-L159

theorem HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps1 (a d m : Nat) (ha : 2 ≤ a) (hd : 2 ≤ d) (_hm : 2 ≤ m) :
    (a - 1) * (d * d) < 2 ^ d * a * (d * m + d - 2 * m) + (a - 1) * m := by sorry
