-- Prove2me | Theorems.hex_c6.hex_af.Thm_HypercubeStarConesSNF_hyp_star_bd_cart_eps1_age3_no_root
-- name    : HypercubeStarConesSNF.hyp_star_bd_cart_eps1_age3_no_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:42.833466+00:00
-- url     : https://prove2.me/theorems/c6afab46-2140-523d-80db-79ec1d51bf09
-- title:
--   Hyp star bd cart eps1 age3 no root: Theorem 2.1(1c): Cartesian eps=1 has NO collapses for a >= 3 globally (2W < U)
-- statement:
--   Theorem 2.1(1c): Cartesian eps=1 has NO collapses for a >= 3 globally (2W < U).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_bd_cart_eps1_age3_no_root` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L198-L225

theorem HypercubeStarConesSNF.hyp_star_bd_cart_eps1_age3_no_root (a d m : Nat) (ha : 3 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    let u := 2 ^ d * (d * (m + 1) + 2)
    let w := (d + 2) * (d + 2) - m
    (a - 1) * w < (a - 2) * u := by sorry
