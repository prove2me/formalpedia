-- Prove2me | Theorems.hex_a7.hex_34.Thm_HypercubeStarConesSNF_strong_d4_sandwich_core
-- name    : HypercubeStarConesSNF.strong_d4_sandwich_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:24.133938+00:00
-- url     : https://prove2.me/theorems/a734990e-dd72-5600-a2c4-496a22c458f0
-- title:
--   Strong d4 sandwich core (ARR-2026-3RS4PXJZTF9AF9D2)
-- statement:
--   Formalized theorem `HypercubeStarConesSNF.strong_d4_sandwich_core` from **Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-Star Cones** (`ARR-2026-3RS4PXJZTF9AF9D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L403-L442

theorem HypercubeStarConesSNF.strong_d4_sandwich_core (k r : Nat) :
    2 * ((4 + k + 1) * (4 + k + 1) * (2 + r) - (4 + k + 2) * (4 + k + 2)) <
      2 ^ (4 + k) * ((4 + k) * (2 + r - 1) - 2) := by sorry
