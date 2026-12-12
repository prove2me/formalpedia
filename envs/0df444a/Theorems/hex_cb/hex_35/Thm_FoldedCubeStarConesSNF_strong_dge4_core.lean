-- Prove2me | Theorems.hex_cb.hex_35.Thm_FoldedCubeStarConesSNF_strong_dge4_core
-- name    : FoldedCubeStarConesSNF.strong_dge4_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:04.218377+00:00
-- url     : https://prove2.me/theorems/cb35bb8d-e62b-5521-88bd-05219ed3af9a
-- title:
--   Strong dge4 core (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.strong_dge4_core` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L110-L139

theorem FoldedCubeStarConesSNF.strong_dge4_core (d : Nat) (hd : 4 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 1) := by sorry
