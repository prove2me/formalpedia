-- Prove2me | Theorems.hex_d3.hex_db.Thm_HypercubeStarConesSNF_hyp_star_bd_cart_eps1_a2_square_iff
-- name    : HypercubeStarConesSNF.hyp_star_bd_cart_eps1_a2_square_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:53.50245+00:00
-- url     : https://prove2.me/theorems/d3db8a7f-4c86-5e20-8f3f-488df11968d4
-- title:
--   Hyp star bd cart eps1 a2 square iff: Theorem 2.1(1b): At a=2, eps=1, theta=0, det B_Star(D, 0) = 0 iff m = (d+2)^2
-- statement:
--   Theorem 2.1(1b): At a=2, eps=1, theta=0, det B_Star(D, 0) = 0 iff m = (d+2)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_bd_cart_eps1_a2_square_iff` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L193-L196

theorem HypercubeStarConesSNF.hyp_star_bd_cart_eps1_a2_square_iff (d m : Int) :
    ((2 : Int) - 1) * ((d + 2) * (d + 2) - m) - ((2 : Int) - 2) * 0 = 0 ↔ m = (d + 2) * (d + 2) := by sorry
