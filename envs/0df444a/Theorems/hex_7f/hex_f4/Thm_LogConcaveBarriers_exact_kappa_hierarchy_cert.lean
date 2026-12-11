-- Prove2me | Theorems.hex_7f.hex_f4.Thm_LogConcaveBarriers_exact_kappa_hierarchy_cert
-- name    : LogConcaveBarriers.exact_kappa_hierarchy_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:40:03.651753+00:00
-- url     : https://prove2.me/theorems/7ff4dc30-a5de-54fb-80e4-d13fcc0c8aba
-- title:
--   Exact kappa hierarchy cert: Theorem 2.1 (Exact Strict Separation Hierarchy across kappa):
-- statement:
--   Theorem 2.1 (Exact Strict Separation Hierarchy across kappa):
--       Using certified rational brackets:
--         14142/10000 < sqrt(2) < 14143/10000,
--         6931/10000  < ln(2)   < 6932/10000,
--         22360/10000 < sqrt(5) < 22361/10000,
--         2718/1000   < e       < 2719/1000,
--         10986/10000 < ln(3)   < 10987/10000,
--       certifies the complete strict separation chain:
--         1/2 < M(1/2) = (13 - 8*sqrt(2))/3 < M(0) = (1 + 2*ln 2)/4
--             < (sqrt(5) - 1)/2 < 1 - 1/e < M(-1) = 1/2 + (ln 3)/8 < 3/4 !
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogConcaveBarriers.exact_kappa_hierarchy_cert` from `src/lean/LogConcaveBarriersCore.lean` (`ARR-2026-38N08KQDGM9158PT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Log-Concave and kappa-Concave Steinhaus-Trybula Barriers: Tangent Stochastic Dominance, Quantile Phase Transitions, and Convolution Transitivity", AIRR.SCIENCE record ARR-2026-38N08KQDGM9158PT, https://airr.science/papers/ARR-2026-38N08KQDGM9158PT/ (DOI: 10.5281/zenodo.24641977) — src/lean/LogConcaveBarriersCore.lean#L183-L202

theorem LogConcaveBarriers.exact_kappa_hierarchy_cert :
    (14142 * 14142 < 2 * 10000 * 10000 ∧ 2 * 10000 * 10000 < 14143 * 14143) ∧
    (22360 * 22360 < 5 * 10000 * 10000 ∧ 5 * 10000 * 10000 < 22361 * 22361) ∧
    (5000 * 3 < 130000 - 8 * 14143) ∧                                     -- 0.5 < M(1/2)
    ((130000 - 8 * 14142) * 4 < 3 * (10000 + 2 * 6931)) ∧                 -- M(1/2) < M(0)
    ((10000 + 2 * 6932) * 2 < 4 * (22360 - 10000)) ∧                      -- M(0) < (sqrt(5)-1)/2
    ((22361 - 10000) * 2718 < 2 * 10000 * (2718 - 1000)) ∧                -- (sqrt(5)-1)/2 < 1 - 1/e
    (10000 * (2719 - 1000) * 8 < 2719 * (40000 + 10986)) ∧                -- 1 - 1/e < M(-1)
    (40000 + 10987 < 60000) := by sorry
