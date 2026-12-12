-- Prove2me | Theorems.hex_a8.hex_4e.Thm_FoldedCubeStarConesSNF_fc_kmax_lt_N
-- name    : FoldedCubeStarConesSNF.fc_kmax_lt_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:21.87124+00:00
-- url     : https://prove2.me/theorems/a84e3d30-bb21-5d8e-b109-ed64d3743e57
-- title:
--   Fc kmax lt N: Maximum base degree satisfies k_{max,theta} <= d+1+m+(d+1)m < N - 1, ensuring diam = 2
-- statement:
--   Maximum base degree satisfies k_{max,theta} <= d+1+m+(d+1)m < N - 1, ensuring diam = 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_kmax_lt_N` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L185-L196

theorem FoldedCubeStarConesSNF.fc_kmax_lt_N (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (d + 1) + m + (d + 1) * m < 2 ^ d * (m + 1) - 1 := by sorry
