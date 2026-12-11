-- Prove2me | Theorems.hex_51.hex_e1.Thm_FiniteFreeAnticommutator_d3_bernstein_M_nonneg
-- name    : FiniteFreeAnticommutator.d3_bernstein_M_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:37:18.797042+00:00
-- url     : https://prove2.me/theorems/51e14b18-e626-5c66-a79d-72a235632a0d
-- title:
--   D3 bernstein M nonneg: Corollary: `-M ≥ 0` for all `x = ta - 1 ≥ 0` and `y = 1 - u ≥ 0`
-- statement:
--   Corollary: `-M ≥ 0` for all `x = ta - 1 ≥ 0` and `y = 1 - u ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_bernstein_M_nonneg` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L250-L270

theorem FiniteFreeAnticommutator.d3_bernstein_M_nonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let ta := 1 + x
    let u  := 1 - y
    0 ≤ ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
        ta * (6 * u * u + 3) - u * u * u - 2 * u := by sorry
