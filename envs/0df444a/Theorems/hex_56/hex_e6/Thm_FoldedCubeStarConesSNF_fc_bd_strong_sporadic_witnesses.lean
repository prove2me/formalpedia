-- Prove2me | Theorems.hex_56.hex_e6.Thm_FoldedCubeStarConesSNF_fc_bd_strong_sporadic_witnesses
-- name    : FoldedCubeStarConesSNF.fc_bd_strong_sporadic_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:13:17.027007+00:00
-- url     : https://prove2.me/theorems/56e67edf-e56e-5c40-a933-44dce90cfbb6
-- title:
--   Fc bd strong sporadic witnesses: Strong theta=2 sporadic witnesses (9, 1, 3, 2, 2) and (6, 1, 3, 4, 2)
-- statement:
--   Strong theta=2 sporadic witnesses (9, 1, 3, 2, 2) and (6, 1, 3, 4, 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_strong_sporadic_witnesses` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L479-L483

theorem FoldedCubeStarConesSNF.fc_bd_strong_sporadic_witnesses :
    (3 * (13 * 2 - 20) = 9 * (7 * 2 - 12)) ∧
    (3 * (13 * 4 - 20) = 6 * (7 * 4 - 12)) ∧
    (3 * (13 * 3 - 20) % (7 * 3 - 12) ≠ 0) := by sorry
