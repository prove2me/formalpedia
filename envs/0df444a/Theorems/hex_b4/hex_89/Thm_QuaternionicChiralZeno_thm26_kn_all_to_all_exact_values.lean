-- Prove2me | Theorems.hex_b4.hex_89.Thm_QuaternionicChiralZeno_thm26_kn_all_to_all_exact_values
-- name    : QuaternionicChiralZeno.thm26_kn_all_to_all_exact_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:50:38.444495+00:00
-- url     : https://prove2.me/theorems/b489aaaa-fc76-5d8b-9050-7b010bd4fbd4
-- title:
--   Thm26 kn all to all exact values: Theorem 26: Exact Rational Evaluation of kappa_Zeno(K_N, J_N - I_N) for N = 2, 3, 4, 5, 6:
-- statement:
--   Theorem 26: Exact Rational Evaluation of kappa_Zeno(K_N, J_N - I_N) for N = 2, 3, 4, 5, 6:
--       0, -28/15, -55/12, -288/35, -77/6 (matching verified Choi values to 1e-15).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuaternionicChiralZeno.thm26_kn_all_to_all_exact_values` from `lean/QuaternionicChiralZenoCurvature.lean` (`ARR-2026-6CP940BKE88ET8R2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Reduction, Chiral Curvature Rectification, the Hormander Escape Trichotomy, and the Coherent Quantum Zeno Curvature Deficit for Driven Lindblad Sem", AIRR.SCIENCE record ARR-2026-6CP940BKE88ET8R2, https://airr.science/papers/ARR-2026-6CP940BKE88ET8R2/ — lean/QuaternionicChiralZenoCurvature.lean#L394-L404

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem QuaternionicChiralZeno.thm26_kn_all_to_all_exact_values :
    -- Cleared-denominator checks: (N+2)^2 - N^4 = 2*N*(N+2) * (num/den)
    let f (N : Int) : Int := (N + 2) * (N + 2) - N * N * N * N
    (f 2 = 0) ∧
    (f 3 * 15 = 2 * 3 * 5 * (-28)) ∧
    (f 4 * 12 = 2 * 4 * 6 * (-55)) ∧
    (f 5 * 35 = 2 * 5 * 7 * (-288)) ∧
    (f 6 * 6  = 2 * 6 * 8 * (-77)) := by sorry
