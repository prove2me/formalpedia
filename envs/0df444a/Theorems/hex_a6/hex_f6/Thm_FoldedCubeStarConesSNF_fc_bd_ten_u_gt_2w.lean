-- Prove2me | Theorems.hex_a6.hex_f6.Thm_FoldedCubeStarConesSNF_fc_bd_ten_u_gt_2w
-- name    : FoldedCubeStarConesSNF.fc_bd_ten_u_gt_2w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:15:15.726685+00:00
-- url     : https://prove2.me/theorems/a6f6ba1e-bfcb-5fbf-9224-9d710db7c206
-- title:
--   Fc bd ten u gt 2w: Tensor det BStar(D, 1): U1 > 2*W1 holds globally for d >= 3, m >= 2, barring ALL roots
-- statement:
--   Tensor det BStar(D, 1): U1 > 2*W1 holds globally for d >= 3, m >= 2, barring ALL roots.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_ten_u_gt_2w` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L452-L477

theorem FoldedCubeStarConesSNF.fc_bd_ten_u_gt_2w (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    2 * ((d + 1) * (d + 1) * m - 4) < 2 ^ (d + 1) * (d * m - 1) := by sorry
