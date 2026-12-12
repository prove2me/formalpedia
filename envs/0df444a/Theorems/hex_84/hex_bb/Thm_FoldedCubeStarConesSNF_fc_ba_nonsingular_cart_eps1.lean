-- Prove2me | Theorems.hex_84.hex_bb.Thm_FoldedCubeStarConesSNF_fc_ba_nonsingular_cart_eps1
-- name    : FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:15:27.146395+00:00
-- url     : https://prove2.me/theorems/84bbe924-7821-520f-80bd-77d6d9a6cba5
-- title:
--   Fc ba nonsingular cart eps1 (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps1` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L277-L285

theorem FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps1 (a d m : Nat) (ha : 2 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (a - 1) * ((d + 1) * (d + 1)) < 2 ^ d * a * ((d - 1) * m + d + 1) + (a - 1) * m := by sorry
