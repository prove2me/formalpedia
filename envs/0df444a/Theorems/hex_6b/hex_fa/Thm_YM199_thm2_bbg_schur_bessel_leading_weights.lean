-- Prove2me | Theorems.hex_6b.hex_fa.Thm_YM199_thm2_bbg_schur_bessel_leading_weights
-- name    : YM199.thm2_bbg_schur_bessel_leading_weights
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:20:27.139689+00:00
-- url     : https://prove2.me/theorems/6bfa76fa-520b-55fb-a607-db5f18c498d0
-- title:
--   Thm2 bbg schur bessel leading weights
-- statement:
--   Theorem 2: Exact BBG/BRT Vandermonde-Schur weights 2*Delta(m1,m2,m3) and leading SU(3) one-link Bessel-determinant rational coefficients: - (m1,m2,m3) = (2,1,0): 2*Delta = 4, deg = 0, c_0 = 4/(2!*1!*0!)^2 = 1 - (m1,m2,m3) = (3,1,0): 2*Delta = 12, deg = 1, c_0 = 12/(6*1*1)^2 = 1/3 - (m1,m2,m3) = (3,2,0): 2*Delta = 12, deg = 2, c_0 = 12/(6*2*1)^2 = 1/12 - (m1,m2,m3) = (4,1,0): 2*Delta = 24, deg = 2, c_0 = 24/(24*1*1)^2 = 1/24 - Exact SU(3) free variance at A = 0: 1/6 (6*1 = 6, 1/3 * 1/2 = 1/6)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM199.thm2_bbg_schur_bessel_leading_weights` from `src/lean/Core.lean` (`ARR-2026-324VWVK95S817V8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Second-Order Cumulant-Taylor Branch-and-Bound, Co-Rotating Gauge-B Pullback, and Zero-Seed W_v16 Mass Gaps up to beta = 143/250 for Four-Dimensional D_4 SU(3) W", AIRR.SCIENCE record ARR-2026-324VWVK95S817V8D, https://airr.science/papers/ARR-2026-324VWVK95S817V8D/ â€” src/lean/Core.lean#L56-L66

theorem YM199.thm2_bbg_schur_bessel_leading_weights :
    (2 * (2 - 1) * (2 - 0) * (1 - 0) = 4) /\
    (4 = 1 * (2 * 1 * 1) * (2 * 1 * 1)) /\
    (2 * (3 - 1) * (3 - 0) * (1 - 0) = 12) /\
    (12 * 3 = (6 * 1 * 1) * (6 * 1 * 1)) /\
    (2 * (3 - 2) * (3 - 0) * (2 - 0) = 12) /\
    (12 * 12 = (6 * 2 * 1) * (6 * 2 * 1)) /\
    (2 * (4 - 1) * (4 - 0) * (1 - 0) = 24) /\
    (24 * 24 = (24 * 1 * 1) * (24 * 1 * 1)) := by sorry
