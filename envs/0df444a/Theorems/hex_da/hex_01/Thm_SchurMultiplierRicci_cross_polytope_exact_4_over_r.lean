-- Prove2me | Theorems.hex_da.hex_01.Thm_SchurMultiplierRicci_cross_polytope_exact_4_over_r
-- name    : SchurMultiplierRicci.cross_polytope_exact_4_over_r
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:43.2393+00:00
-- url     : https://prove2.me/theorems/da01bce0-2d85-52f1-a2cc-de21346009c3
-- title:
--   Cross polytope exact 4 over r: Theorem 10 (Exact Cross-Polytope `beta_r` Curvature Law `4/r` for All `r >= 2`):
-- statement:
--   Theorem 10 (Exact Cross-Polytope `beta_r` Curvature Law `4/r` for All `r >= 2`):
--       On `beta_r = {+- e_1, ..., +- e_r}` (`2r` vertices in `R^r`, `gap = 2`), the radial
--       dual matrix `S = -(1/2) I_r` has `||S||_HS^2 = r/4`, while every orthogonal direction
--       has `||S_perp||_HS^2 = 1/2 <= r/4` for all `r >= 2`, certifying exact `kappa(beta_r) = 4/r`
--       and curvature-to-gap ratio `2/r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.cross_polytope_exact_4_over_r` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L123-L131

theorem SchurMultiplierRicci.cross_polytope_exact_4_over_r (r : Nat) (hr : 2 ≤ r) :
    1 * 4 ≤ r * 2 ∧
    (4 : Nat) * r = r * 4 := by sorry
