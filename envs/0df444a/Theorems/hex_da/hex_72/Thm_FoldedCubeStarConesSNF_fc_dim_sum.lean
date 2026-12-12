-- Prove2me | Theorems.hex_da.hex_72.Thm_FoldedCubeStarConesSNF_fc_dim_sum
-- name    : FoldedCubeStarConesSNF.fc_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:17.588847+00:00
-- url     : https://prove2.me/theorems/da72f744-e3eb-57f6-a5d8-fabb4c3bcdb5
-- title:
--   Fc dim sum: Vertex count V = a + 2^d (m + 1) >= 25 globally
-- statement:
--   Vertex count V = a + 2^d (m + 1) >= 25 globally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_dim_sum` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L178-L183

theorem FoldedCubeStarConesSNF.fc_dim_sum (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    25 ≤ a + 2 ^ d * (m + 1) := by sorry
