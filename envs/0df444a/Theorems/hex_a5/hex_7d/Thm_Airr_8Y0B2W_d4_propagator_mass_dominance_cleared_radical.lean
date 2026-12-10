-- Prove2me | Theorems.hex_a5.hex_7d.Thm_Airr_8Y0B2W_d4_propagator_mass_dominance_cleared_radical
-- name    : Airr_8Y0B2W.d4_propagator_mass_dominance_cleared_radical
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:24:06.107621+00:00
-- url     : https://prove2.me/theorems/a57de216-4798-59e2-98fd-e9f3fd264a13
-- title:
--   D4 propagator mass dominance cleared radical (ARR-2026-0BA895MCWC8Y0B2W)
-- statement:
--   Formalized theorem `Airr_8Y0B2W.d4_propagator_mass_dominance_cleared_radical` from **Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-SU(N) Gauge-Invariant Determinant-Ratio Bounds** (`ARR-2026-0BA895MCWC8Y0B2W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0BA895MCWC8Y0B2W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-S", AIRR.SCIENCE record ARR-2026-0BA895MCWC8Y0B2W, https://airr.science/papers/ARR-2026-0BA895MCWC8Y0B2W/ — src/lean/Core.lean#L64-L89

theorem Airr_8Y0B2W.d4_propagator_mass_dominance_cleared_radical (p' q : Nat) :
    let p := p' + 1
    let m2_num := p * p
    let q2 := q * q
    let lhs := (16 * q2 + 2 * m2_num) * (16 * q2 + 2 * m2_num)
    let rhs := 256 * q2 * q2 + 64 * q2 * m2_num
    rhs < lhs := by sorry
