-- Prove2me | Theorems.hex_90.hex_cc.Thm_SchurMultiplierRicci_regular_simplex_exact_all_d
-- name    : SchurMultiplierRicci.regular_simplex_exact_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:37.916021+00:00
-- url     : https://prove2.me/theorems/90ccf0df-96bd-5ee9-8063-ffbdf504d0ce
-- title:
--   Regular simplex exact all d: Theorem 9 (Exact Regular `(d-1)`-Simplex Curvature `1/2 + 1/d` for All `d >= 2`):
-- statement:
--   Theorem 9 (Exact Regular `(d-1)`-Simplex Curvature `1/2 + 1/d` for All `d >= 2`):
--       On `K_d` (`L^2 = 1`), the centered Gram matrix `G = (1/2)(I_{d-1} + J_{d-1})` and its
--       Hadamard square `G o G = (1/4)(3 I_{d-1} + J_{d-1})` have exact eigenvalue ratios:
--       `3/2` on `1^perp` and `(d + 2)/(2 d) = 1/2 + 1/d` on `1`, with `(d + 2)/(2 d) < 3/2`
--       strictly for all `d >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.regular_simplex_exact_all_d` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L113-L121

theorem SchurMultiplierRicci.regular_simplex_exact_all_d (d : Nat) (hd : 2 ≤ d) :
    (d + 2) * 2 < 3 * (2 * d) ∧
    2 * (d + 2) = 2 * d + 4 := by sorry
