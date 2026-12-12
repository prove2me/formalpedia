-- Prove2me | Theorems.hex_ba.hex_e4.Thm_FoldedCubeStarConesSNF_pow2_mul_d_gt_twice_sq
-- name    : FoldedCubeStarConesSNF.pow2_mul_d_gt_twice_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:13:52.716519+00:00
-- url     : https://prove2.me/theorems/bae40c83-b746-5bf8-a752-bcde4c3307dc
-- title:
--   Pow2 mul d gt twice sq (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.pow2_mul_d_gt_twice_sq` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L50-L79

theorem FoldedCubeStarConesSNF.pow2_mul_d_gt_twice_sq (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 1) * (d + 1)) < 2 ^ (d + 1) * d := by sorry
