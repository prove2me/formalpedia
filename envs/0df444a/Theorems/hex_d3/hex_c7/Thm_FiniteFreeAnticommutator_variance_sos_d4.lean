-- Prove2me | Theorems.hex_d3.hex_c7.Thm_FiniteFreeAnticommutator_variance_sos_d4
-- name    : FiniteFreeAnticommutator.variance_sos_d4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:34:48.397343+00:00
-- url     : https://prove2.me/theorems/d3c7b014-e6cc-51b4-badb-09d47ae3b5db
-- title:
--   Variance sos d4: Theorem 2.1(b): Exact sum-of-squares decomposition of `V_4(a1, a2, a3, a4) = 3 s1^2 - 8 s2`
-- statement:
--   Theorem 2.1(b): Exact sum-of-squares decomposition of `V_4(a1, a2, a3, a4) = 3 s1^2 - 8 s2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.variance_sos_d4` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L59-L66

theorem FiniteFreeAnticommutator.variance_sos_d4 (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    3 * (s1 * s1) - 8 * s2 =
      (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
      (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) := by sorry
