-- Prove2me | Theorems.hex_b8.hex_0c.Thm_FiniteFreeAnticommutator_proj_U4_P3_P3_factorization
-- name    : FiniteFreeAnticommutator.proj_U4_P3_P3_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:19.347968+00:00
-- url     : https://prove2.me/theorems/b80c5edd-9830-5faf-bdc6-43ed3ca92501
-- title:
--   Proj U4 P3 P3 factorization: Theorem 4.1: Exact factorization for `U(4)` `(P_3, P_3)` (`r + s > d` regime,
-- statement:
--   Theorem 4.1: Exact factorization for `U(4)` `(P_3, P_3)` (`r + s > d` regime,
--       `n_0 = 0, n_2 = 2`): `20 P(x) = (x - 2)^2 (20 x^2 - 10 x - 3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.proj_U4_P3_P3_factorization` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L315-L320

theorem FiniteFreeAnticommutator.proj_U4_P3_P3_factorization (x : Int) :
    20 * x * x * x * x - 90 * x * x * x + 117 * x * x - 28 * x - 12 =
      (x - 2) * (x - 2) * (20 * x * x - 10 * x - 3) := by sorry
