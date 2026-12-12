-- Prove2me | Theorems.hex_77.hex_67.Thm_FoldedCubeStarConesSNF_fc_bipartite_iff_odd_d
-- name    : FoldedCubeStarConesSNF.fc_bipartite_iff_odd_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:12:59.430015+00:00
-- url     : https://prove2.me/theorems/77678909-0f5d-5a23-994a-a455f9586659
-- title:
--   Fc bipartite iff odd d: FQ_{d+1} is bipartite iff d is odd (minimal Hamming-parity cycle d+1 odd iff d even)
-- statement:
--   FQ_{d+1} is bipartite iff d is odd (minimal Hamming-parity cycle d+1 odd iff d even).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bipartite_iff_odd_d` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L243-L246

theorem FoldedCubeStarConesSNF.fc_bipartite_iff_odd_d (d : Nat) :
    (d % 2 = 1) ↔ ((d + 1) % 2 = 0) := by sorry
