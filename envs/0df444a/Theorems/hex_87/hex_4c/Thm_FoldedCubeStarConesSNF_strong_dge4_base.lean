-- Prove2me | Theorems.hex_87.hex_4c.Thm_FoldedCubeStarConesSNF_strong_dge4_base
-- name    : FoldedCubeStarConesSNF.strong_dge4_base
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:10.611958+00:00
-- url     : https://prove2.me/theorems/874cd914-e84f-556b-af0f-a93fec467d81
-- title:
--   Strong dge4 base (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.strong_dge4_base` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L141-L173

theorem FoldedCubeStarConesSNF.strong_dge4_base (d : Nat) (hd : 4 ≤ d) :
    2 * (2 * ((d + 2) * (d + 2)) - (d + 3) * (d + 3)) < 2 ^ d * (d - 1) := by sorry
