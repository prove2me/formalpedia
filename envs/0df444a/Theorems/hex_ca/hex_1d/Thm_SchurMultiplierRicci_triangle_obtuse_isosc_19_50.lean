-- Prove2me | Theorems.hex_ca.hex_1d.Thm_SchurMultiplierRicci_triangle_obtuse_isosc_19_50
-- name    : SchurMultiplierRicci.triangle_obtuse_isosc_19_50
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:25.87817+00:00
-- url     : https://prove2.me/theorems/ca1d589c-60da-578e-ac9c-7a731a089408
-- title:
--   Triangle obtuse isosc 19 50: Theorem 7 (Exact Obtuse Isosceles Triangle `(1, 1, 9/5)` Curvature `19/50`):
-- statement:
--   Theorem 7 (Exact Obtuse Isosceles Triangle `(1, 1, 9/5)` Curvature `19/50`):
--       For `c = 1 - (9/5)^2 / 2 = -31/50`, `1 + c = 19/50` is strictly smaller than the
--       acute branch `(50^2 + 31^2)/(50 * 19) = 3461/950`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.triangle_obtuse_isosc_19_50` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L96-L102

theorem SchurMultiplierRicci.triangle_obtuse_isosc_19_50 :
    (50 + (-31) : Int) = 19 ∧
    19 * (50 * 19) < (50 * 50 + (-31) * (-31)) * 50 := by sorry
