-- Prove2me | Theorems.hex_b3.hex_d5.Thm_HypercubeStarConesSNF_hyp_star_strong_d34_sandwiches
-- name    : HypercubeStarConesSNF.hyp_star_strong_d34_sandwiches
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:48.815276+00:00
-- url     : https://prove2.me/theorems/b3d5fbb7-3426-571e-8d31-4359a1ce5bce
-- title:
--   Hyp star strong d34 sandwiches: Theorem 2.1(3c): Strong d >= 3 eps=0 bound W_2 < M_2 and d >= 4 eps=1 bound 2*W_2 < M_2
-- statement:
--   Theorem 2.1(3c): Strong d >= 3 eps=0 bound W_2 < M_2 and d >= 4 eps=1 bound 2*W_2 < M_2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_strong_d34_sandwiches` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L444-L467

theorem HypercubeStarConesSNF.hyp_star_strong_d34_sandwiches (d m : Nat) (hm : 2 ≤ m) :
    (3 ≤ d → (d + 1) * (d + 1) * m - (d + 2) * (d + 2) < 2 ^ d * (d * (m - 1) - 2)) ∧
    (4 ≤ d → 2 * ((d + 1) * (d + 1) * m - (d + 2) * (d + 2)) < 2 ^ d * (d * (m - 1) - 2)) := by sorry
