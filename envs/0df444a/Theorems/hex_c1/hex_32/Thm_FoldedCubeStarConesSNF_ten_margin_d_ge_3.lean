-- Prove2me | Theorems.hex_c1.hex_32.Thm_FoldedCubeStarConesSNF_ten_margin_d_ge_3
-- name    : FoldedCubeStarConesSNF.ten_margin_d_ge_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:51.293665+00:00
-- url     : https://prove2.me/theorems/c132e7c7-2525-5333-9329-5c8620f1274a
-- title:
--   Ten margin d ge 3 (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.ten_margin_d_ge_3` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L415-L450

theorem FoldedCubeStarConesSNF.ten_margin_d_ge_3 (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 1) * (d + 1)) + 2 ^ d ≤ 2 ^ (d + 1) * d := by sorry
