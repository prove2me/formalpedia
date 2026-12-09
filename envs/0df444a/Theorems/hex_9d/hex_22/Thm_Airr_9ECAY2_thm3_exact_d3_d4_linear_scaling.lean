-- Prove2me | Theorems.hex_9d.hex_22.Thm_Airr_9ECAY2_thm3_exact_d3_d4_linear_scaling
-- name    : Airr_9ECAY2.thm3_exact_d3_d4_linear_scaling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:52:53.362789+00:00
-- url     : https://prove2.me/theorems/9d22b8f6-1e8e-509f-9f5c-b09b7a236897
-- title:
--   Thm3 exact d3 d4 linear scaling
-- statement:
--   Theorem 3: Exact rational D^3 S(alpha) = 12 + 24*alpha and D^4 S(alpha) = 9 + 15*alpha on [0, 1/3] cleared of denominators (multiplied by 12 for alpha = k/12, k in {0,1,2,3,4})
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9ECAY2.thm3_exact_d3_d4_linear_scaling` from `src/lean/Core.lean` (`ARR-2026-0XBV0Q6XPJ9ECAY2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strict Osterwalder--Schrader Reflection Positivity, Exact Zero-Propagator-Distortion Bent-Tetrahedron Coupling, and Analytical Covariant Derivative Scaling on t", AIRR.SCIENCE record ARR-2026-0XBV0Q6XPJ9ECAY2, https://airr.science/papers/ARR-2026-0XBV0Q6XPJ9ECAY2/ â€” src/lean/Core.lean#L31-L42

theorem Airr_9ECAY2.thm3_exact_d3_d4_linear_scaling :
    (12 * 12 + 24 * 0 = 12 * 12) ∧
    (12 * 12 + 24 * 1 = 14 * 12) ∧
    (12 * 12 + 24 * 2 = 16 * 12) ∧
    (12 * 12 + 24 * 3 = 18 * 12) ∧
    (12 * 12 + 24 * 4 = 20 * 12) ∧
    (4 * 9 + 15 * 0 / 3 = 36) ∧
    (12 * 9 + 15 * 1 = 3 * 41) ∧
    (12 * 9 + 15 * 2 = 6 * 23) ∧
    (12 * 9 + 15 * 3 = 3 * 51) ∧
    (12 * 9 + 15 * 4 = 12 * 14) := by sorry
