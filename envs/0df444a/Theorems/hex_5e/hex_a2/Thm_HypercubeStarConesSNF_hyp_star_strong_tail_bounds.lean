-- Prove2me | Theorems.hex_5e.hex_a2.Thm_HypercubeStarConesSNF_hyp_star_strong_tail_bounds
-- name    : HypercubeStarConesSNF.hyp_star_strong_tail_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:17.589108+00:00
-- url     : https://prove2.me/theorems/5ea267e4-b2ec-53bc-aa00-1af0f4d35bc0
-- title:
--   Hyp star strong tail bounds: Theorem 2.1(3b): Global Strong tail bounds (eps=1 d=3 and eps=0 d=2)
-- statement:
--   Theorem 2.1(3b): Global Strong tail bounds (eps=1 d=3 and eps=0 d=2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_strong_tail_bounds` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L384-L388

theorem HypercubeStarConesSNF.hyp_star_strong_tail_bounds (m : Nat) :
    (3 ≤ m → 5 < 8 * m - 15 ∧ (32 * m - 55) = 4 * (8 * m - 15) + 5) ∧
    (5 ≤ m → m < 3 * m - 8 ∧ (14 * m - 32) = 2 * (6 * m - 16) + 2 * m) := by sorry
