-- Prove2me | Theorems.hex_5a.hex_1c.Thm_HypercubeStarConesSNF_hyp_star_two_sq_lt_pow2_3d
-- name    : HypercubeStarConesSNF.hyp_star_two_sq_lt_pow2_3d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:54.269105+00:00
-- url     : https://prove2.me/theorems/5a1cd38b-c7bc-5688-bde7-5cafb6be0160
-- title:
--   Hyp star two sq lt pow2 3d: Auxiliary dominance: 2 * (d + 2)^2 < 2^d * (3d + 2) for all d >= 3
-- statement:
--   Auxiliary dominance: 2 * (d + 2)^2 < 2^d * (3d + 2) for all d >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_two_sq_lt_pow2_3d` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L109-L124

theorem HypercubeStarConesSNF.hyp_star_two_sq_lt_pow2_3d (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (3 * d + 2) := by sorry
