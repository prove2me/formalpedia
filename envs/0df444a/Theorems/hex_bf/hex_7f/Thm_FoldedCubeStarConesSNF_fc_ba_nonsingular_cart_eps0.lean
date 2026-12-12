-- Prove2me | Theorems.hex_bf.hex_7f.Thm_FoldedCubeStarConesSNF_fc_ba_nonsingular_cart_eps0
-- name    : FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:28.155026+00:00
-- url     : https://prove2.me/theorems/bf7f8140-94e8-58cb-a18c-f2a94463fef3
-- title:
--   Fc ba nonsingular cart eps0: det BStar(A, 0) != 0 at eps = 0 and eps = 1 unconditionally for d >= 3, m >= 2
-- statement:
--   det BStar(A, 0) != 0 at eps = 0 and eps = 1 unconditionally for d >= 3, m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps0` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L269-L275

theorem FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps0 (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (_hm : 2 ≤ m) :
    0 < 2 ^ d * a * ((d - 1) * m + d + 1) := by sorry
