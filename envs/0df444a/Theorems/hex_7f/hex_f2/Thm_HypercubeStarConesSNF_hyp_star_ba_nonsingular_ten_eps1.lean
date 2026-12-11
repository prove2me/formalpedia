-- Prove2me | Theorems.hex_7f.hex_f2.Thm_HypercubeStarConesSNF_hyp_star_ba_nonsingular_ten_eps1
-- name    : HypercubeStarConesSNF.hyp_star_ba_nonsingular_ten_eps1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:00.490085+00:00
-- url     : https://prove2.me/theorems/7ff21893-6046-53b3-8add-0721c85fe2fb
-- title:
--   Hyp star ba nonsingular ten eps1: Theorem 2.1(0b): Tensor eps=1 adjacency quotient B_Star(A, 1) never vanishes: (a-1)*d < 2^(d+1)*a
-- statement:
--   Theorem 2.1(0b): Tensor eps=1 adjacency quotient B_Star(A, 1) never vanishes: (a-1)*d < 2^(d+1)*a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_ba_nonsingular_ten_eps1` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L133-L143

theorem HypercubeStarConesSNF.hyp_star_ba_nonsingular_ten_eps1 (a d : Nat) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (a - 1) * d < 2 ^ (d + 1) * a := by sorry
