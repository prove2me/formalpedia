-- Prove2me | Theorems.hex_89.hex_4d.Thm_DenseClusteringDyadicV3_ising_2x2_transfer_operator_exact_gap
-- name    : DenseClusteringDyadicV3.ising_2x2_transfer_operator_exact_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:38.000144+00:00
-- url     : https://prove2.me/theorems/894dedca-f4b9-55af-9c66-fefd33a1e2f3
-- title:
--   Ising 2x2 transfer operator exact gap: Theorem 4.4: Exact 2×2 symmetric Ising transfer operator benchmark constructed directly from T - P
-- statement:
--   Theorem 4.4: Exact 2×2 symmetric Ising transfer operator benchmark constructed directly from T - P.
--       For T_scaled = [[p, q], [q, p]] (representing T = (1/(p+q)) [[p, q], [q, p]] with p > q > 0)
--       and vacuum projection P_one = [[1,1],[1,1]] (so P = 1/2 * P_one):
--       S_scaled := 2*T_scaled - (p+q)*P_one = (p-q)*[[1,-1],[-1,1]] satisfies S_scaled * (1, 1) = (0, 0),
--       S_scaled^2 = 2*(p-q)*S_scaled, and ‖S_scaled v‖^2 = 2*(p-q)^2*(v1-v2)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.ising_2x2_transfer_operator_exact_gap` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L425-L445

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.ising_2x2_transfer_operator_exact_gap (p q : Int) :
    let T_sc : Mat2 := ⟨p, q, q, p⟩
    let P_one : Mat2 := ⟨1, 1, 1, 1⟩
    let S : Mat2 := Mat2.sub (Mat2.smul 2 T_sc) (Mat2.smul (p + q) P_one)
    (S = ⟨p - q, -(p - q), -(p - q), p - q⟩) ∧
    (Mat2.apply S 1 1 = (0, 0)) ∧
    (Mat2.mul S S = Mat2.smul (2 * (p - q)) S) ∧
    (∀ v1 v2 : Int, normSq2 (Mat2.apply S v1 v2) = 2 * (p - q) * (p - q) * (v1 - v2) * (v1 - v2)) := by sorry
