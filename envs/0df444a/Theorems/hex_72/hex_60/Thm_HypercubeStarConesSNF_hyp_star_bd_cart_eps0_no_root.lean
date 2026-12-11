-- Prove2me | Theorems.hex_72.hex_60.Thm_HypercubeStarConesSNF_hyp_star_bd_cart_eps0_no_root
-- name    : HypercubeStarConesSNF.hyp_star_bd_cart_eps0_no_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:36.355819+00:00
-- url     : https://prove2.me/theorems/72609300-4f08-5a78-ac32-b3f276571336
-- title:
--   Hyp star bd cart eps0 no root: Theorem 2.1(1a): Cartesian eps=0 distance quotient never vanishes (strict U > W and 3a-4 >= 2(a-1))
-- statement:
--   Theorem 2.1(1a): Cartesian eps=0 distance quotient never vanishes (strict U > W and 3a-4 >= 2(a-1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_bd_cart_eps0_no_root` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L161-L191

theorem HypercubeStarConesSNF.hyp_star_bd_cart_eps0_no_root (a d m : Nat) (_ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    let u := 2 ^ d * (d * (m + 1) + 2)
    let w := (d + 2) * (d + 2)
    (a = 1 → u ≠ 0) ∧ (2 ≤ a → 2 * (a - 1) * w < (3 * a - 4) * u) := by sorry
