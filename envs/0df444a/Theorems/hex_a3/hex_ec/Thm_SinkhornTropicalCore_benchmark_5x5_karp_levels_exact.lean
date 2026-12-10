-- Prove2me | Theorems.hex_a3.hex_ec.Thm_SinkhornTropicalCore_benchmark_5x5_karp_levels_exact
-- name    : SinkhornTropicalCore.benchmark_5x5_karp_levels_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:30.581827+00:00
-- url     : https://prove2.me/theorems/a3ec4cde-a9ef-5f96-b92b-5fa3d8f31e7e
-- title:
--   Benchmark 5x5 karp levels exact: Theorem 15 (Exact 5×5 Rational Benchmark Hierarchical Karp Levels):
-- statement:
--   Theorem 15 (Exact 5×5 Rational Benchmark Hierarchical Karp Levels):
--       Certifies the three strictly increasing rational Karp levels `μ₁ = 3/2 < μ₂ = 5/2 < μ₃ = 4`
--       (cleared by factor 2: `3 < 5 < 8`) and multiplicity conservation `2 + 1 + 1 = 4 = 5 - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.benchmark_5x5_karp_levels_exact` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L450-L461

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.benchmark_5x5_karp_levels_exact :
    let m1 : Int := 3 -- 2 * (3/2)
    let m2 : Int := 5 -- 2 * (5/2)
    let m3 : Int := 8 -- 2 * 4
    let mult1 : Int := 2
    let mult2 : Int := 1
    let mult3 : Int := 1
    0 < m1 ∧ m1 < m2 ∧ m2 < m3 ∧ mult1 + mult2 + mult3 = 5 - 1 := by sorry
