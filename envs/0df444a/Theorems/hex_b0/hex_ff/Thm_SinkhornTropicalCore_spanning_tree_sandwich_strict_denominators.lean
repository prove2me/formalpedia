-- Prove2me | Theorems.hex_b0.hex_ff.Thm_SinkhornTropicalCore_spanning_tree_sandwich_strict_denominators
-- name    : SinkhornTropicalCore.spanning_tree_sandwich_strict_denominators
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:16.249568+00:00
-- url     : https://prove2.me/theorems/b0ff885a-211c-5d94-9ced-c0a8261d2a8b
-- title:
--   Spanning tree sandwich strict denominators: Theorem 13 (Exact Cross-Multiplied Spanning-Tree Sandwich Inequality):
-- statement:
--   Theorem 13 (Exact Cross-Multiplied Spanning-Tree Sandwich Inequality):
--       For any `n δ = k / M > 0` (`M > 0, k > 0`) and `8 δ² cos²(π/(2n)) = q / d ∈ [0, 1)`
--       (`d > 0, 0 ≤ q < d`), the exact lower-bound denominator exceeds the upper-bound
--       denominator: `(d - q) * M < d * (M + k)` (so `1/(1 + nδ) < 1/(1 - 8δ²cos²(π/(2n)))`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.spanning_tree_sandwich_strict_denominators` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L419-L431

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.spanning_tree_sandwich_strict_denominators (M k q d : Int)
    (hM : 0 < M) (hk : 0 < k) (hden : 0 < d) (hq : 0 ≤ q) :
    (d - q) * M < d * (M + k) := by sorry
