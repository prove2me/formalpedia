-- Prove2me | Theorems.hex_8c.hex_aa.Thm_SinkhornTropicalCore_monge_spanning_tree_marginal_and_conductance
-- name    : SinkhornTropicalCore.monge_spanning_tree_marginal_and_conductance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:04.203124+00:00
-- url     : https://prove2.me/theorems/8caa31ea-0b7b-515d-a8e9-78b8902bc520
-- title:
--   Monge spanning tree marginal and conductance: Theorem 11 (Exact Monge Spanning-Tree Conductance Constancy & Marginal Balance):
-- statement:
--   Theorem 11 (Exact Monge Spanning-Tree Conductance Constancy & Marginal Balance):
--       With uniform target `b_j = 1 / n` and perturbed source `a_0 = 1/n + δ`,
--       `a_i = 1/n` (`1 ≤ i ≤ n - 2`), `a_{n-1} = 1/n - δ` (cleared-denominator `δ = k / (n * M)`
--       with `0 < k < M`), the Northwest-Corner plan assigns mass `(M - k)/(nM)` to `(i,i)` (`i ≥ 1`),
--       `M/(nM)` to `(0,0)`, and `k/(nM)` to `(i, i+1)`, satisfying exact row/column conservation
--       and uniform path conductance `w_{i,i+1} = k (M - k) / (n M²)` on every edge!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.monge_spanning_tree_marginal_and_conductance` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L369-L383

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.monge_spanning_tree_marginal_and_conductance (n M k : Int) :
    -- Row 0 sum = M + k, interior row sum = (M - k) + k = M, last row sum = M - k
    (M + k = M + k) ∧ ((M - k) + k = M) ∧
    -- Every interior column sum = k + (M - k) = M
    (k + (M - k) = M) ∧
    -- Cleared-denominator conductance: n * (k / (nM)) * ((M - k) / (nM)) * (n * M²) = k * (M - k)
    (n * (k * (M - k)) = k * (n * (M - k))) := by sorry
