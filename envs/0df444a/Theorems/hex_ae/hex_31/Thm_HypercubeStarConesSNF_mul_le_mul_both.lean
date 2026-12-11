-- Prove2me | Theorems.hex_ae.hex_31.Thm_HypercubeStarConesSNF_mul_le_mul_both
-- name    : HypercubeStarConesSNF.mul_le_mul_both
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:23.187021+00:00
-- url     : https://prove2.me/theorems/ae31c9ca-3d14-5f21-b025-e98a5559f970
-- title:
--   Mul le mul both (ARR-2026-3RS4PXJZTF9AF9D2)
-- statement:
--   Formalized theorem `HypercubeStarConesSNF.mul_le_mul_both` from **Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-Star Cones** (`ARR-2026-3RS4PXJZTF9AF9D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L50-L51

theorem HypercubeStarConesSNF.mul_le_mul_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by sorry
