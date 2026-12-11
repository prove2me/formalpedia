-- Prove2me | Theorems.hex_56.hex_6c.Thm_HypercubeStarConesSNF_hyp_star_dual_bipartite
-- name    : HypercubeStarConesSNF.hyp_star_dual_bipartite
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:35.656712+00:00
-- url     : https://prove2.me/theorems/566ceffe-d238-5562-97c6-65e2495f3db9
-- title:
--   Hyp star dual bipartite: Dual-channel bipartite 2-coloring for both Cartesian (theta=0) and Tensor (theta=1)
-- statement:
--   Dual-channel bipartite 2-coloring for both Cartesian (theta=0) and Tensor (theta=1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_dual_bipartite` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L96-L102

theorem HypercubeStarConesSNF.hyp_star_dual_bipartite (w1 w2 c1 c2 : Nat) :
    ((w1 + w2) % 2 = 1 → c1 = c2 → (w1 + c1) % 2 ≠ (w2 + c2) % 2) ∧
    ((w1 + w2) % 2 = 1 → (c1 + c2) % 2 = 1 → w1 % 2 ≠ w2 % 2) := by sorry
