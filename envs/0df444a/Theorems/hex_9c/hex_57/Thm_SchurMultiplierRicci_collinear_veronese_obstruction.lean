-- Prove2me | Theorems.hex_9c.hex_57.Thm_SchurMultiplierRicci_collinear_veronese_obstruction
-- name    : SchurMultiplierRicci.collinear_veronese_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:02.120532+00:00
-- url     : https://prove2.me/theorems/9c575ca2-d972-5683-850d-559a4ffe9ddb
-- title:
--   Collinear veronese obstruction: Theorem 3 (Universal Collinear Zero-Curvature Obstruction):
-- statement:
--   Theorem 3 (Universal Collinear Zero-Curvature Obstruction):
--       If `u_2 = a * u_1` with `u_1 != 0`, `a != 0`, `a != 1` (three collinear points in
--       any Euclidean space), the explicit weights `w_1 = a^2`, `w_2 = -1` annihilate
--       the Veronese quadratic sum `w_1 u_1^2 + w_2 u_2^2 = 0` while keeping the linear
--       sum `w_1 u_1 + w_2 u_2 = a * (a - 1) * u_1 != 0`, forcing `kappa = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.collinear_veronese_obstruction` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L36-L57

theorem SchurMultiplierRicci.collinear_veronese_obstruction (u1 a : Int) (hu : u1 ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (a * a) * (u1 * u1) + (-1) * ((a * u1) * (a * u1)) = 0 ∧
    (a * a) * u1 + (-1) * (a * u1) ≠ 0 := by sorry
