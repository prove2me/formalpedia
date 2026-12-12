-- Prove2me | Theorems.hex_79.hex_67.Thm_FoldedCubeStarConesSNF_pow2_cart_dominates
-- name    : FoldedCubeStarConesSNF.pow2_cart_dominates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:15:03.910679+00:00
-- url     : https://prove2.me/theorems/7967683e-9ba9-5e83-9a4e-8e09775a355a
-- title:
--   Pow2 cart dominates (ARR-2026-32XZVAKQZ49XCS73)
-- statement:
--   Formalized theorem `FoldedCubeStarConesSNF.pow2_cart_dominates` from **Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotient Classifications** (`ARR-2026-32XZVAKQZ49XCS73`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L255-L267

theorem FoldedCubeStarConesSNF.pow2_cart_dominates (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (d + 1) * (d + 1) < 2 ^ d * ((d - 1) * m + d + 1) := by sorry
