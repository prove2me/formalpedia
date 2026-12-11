-- Prove2me | Theorems.hex_d1.hex_32.Thm_FiniteFreeAnticommutator_variance_nonneg_d3
-- name    : FiniteFreeAnticommutator.variance_nonneg_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:37:01.225665+00:00
-- url     : https://prove2.me/theorems/d132525c-3d18-5ffc-98d0-fa70f62f1cee
-- title:
--   Variance nonneg d3: Corollary: `V_3(a1, a2, a3) ≥ 0` for all integer spectra
-- statement:
--   Corollary: `V_3(a1, a2, a3) ≥ 0` for all integer spectra.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.variance_nonneg_d3` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L47-L57

theorem FiniteFreeAnticommutator.variance_nonneg_d3 (a1 a2 a3 : Int) :
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    0 ≤ 2 * (s1 * s1) - 6 * s2 := by sorry
