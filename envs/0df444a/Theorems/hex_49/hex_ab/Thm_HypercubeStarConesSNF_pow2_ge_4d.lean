-- Prove2me | Theorems.hex_49.hex_ab.Thm_HypercubeStarConesSNF_pow2_ge_4d
-- name    : HypercubeStarConesSNF.pow2_ge_4d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:23.711231+00:00
-- url     : https://prove2.me/theorems/49ab5b57-f816-5e62-9370-4fd6afa45e10
-- title:
--   Pow2 ge 4d (ARR-2026-3RS4PXJZTF9AF9D2)
-- statement:
--   Formalized theorem `HypercubeStarConesSNF.pow2_ge_4d` from **Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-Star Cones** (`ARR-2026-3RS4PXJZTF9AF9D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L390-L401

theorem HypercubeStarConesSNF.pow2_ge_4d (d : Nat) (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by sorry
