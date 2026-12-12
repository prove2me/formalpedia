-- Prove2me | Theorems.hex_d1.hex_c4.Thm_FoldedCubeStarConesSNF_strong_core_d_ge_3
-- name    : FoldedCubeStarConesSNF.strong_core_d_ge_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:13:58.18276+00:00
-- url     : https://prove2.me/theorems/d1c4f603-45f9-5c93-a202-752a102dad76
-- title:
--   Strong core d ge 3 (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.strong_core_d_ge_3` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L81-L108

theorem FoldedCubeStarConesSNF.strong_core_d_ge_3 (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 5) := by sorry
