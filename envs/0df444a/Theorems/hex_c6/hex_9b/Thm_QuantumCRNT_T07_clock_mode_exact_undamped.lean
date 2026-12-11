-- Prove2me | Theorems.hex_c6.hex_9b.Thm_QuantumCRNT_T07_clock_mode_exact_undamped
-- name    : QuantumCRNT.T07_clock_mode_exact_undamped
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:31:17.237977+00:00
-- url     : https://prove2.me/theorems/c69bded9-a7a4-50c0-acb9-040f7f1bf4c7
-- title:
--   T07 clock mode exact undamped: T07: Exact factorization of the Block 5 clock quadratic at gamma_phi = 0 (real and imag parts):
-- statement:
--   T07: Exact factorization of the Block 5 clock quadratic at gamma_phi = 0 (real and imag parts):
--       For lam = a + i*b, (a + i*b)^2 + (km/2 + i*w)*(a + i*b) + (2*w^2 + i*w*km) = 0
--       vanishes identically at the purely imaginary clock mode (a = 0, b = -2*w).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T07_clock_mode_exact_undamped` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L122-L138

theorem QuantumCRNT.T07_clock_mode_exact_undamped (km w : Int) :
    2 * (0 * 0 - (-2 * w) * (-2 * w)) + km * 0 - 2 * w * (-2 * w) + 4 * (w * w) = 0 ∧
    4 * 0 * (-2 * w) + km * (-2 * w) + 2 * w * 0 + 2 * w * km = 0 := by sorry
