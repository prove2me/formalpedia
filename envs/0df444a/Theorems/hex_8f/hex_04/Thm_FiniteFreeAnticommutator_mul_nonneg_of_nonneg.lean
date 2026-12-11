-- Prove2me | Theorems.hex_8f.hex_04.Thm_FiniteFreeAnticommutator_mul_nonneg_of_nonneg
-- name    : FiniteFreeAnticommutator.mul_nonneg_of_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:34:30.815886+00:00
-- url     : https://prove2.me/theorems/8f04c45a-0c61-5836-86c2-866fdda87fbf
-- title:
--   Mul nonneg of nonneg (ARR-2026-7V8XVAWJ618FDAKZ)
-- statement:
--   Formalized theorem `FiniteFreeAnticommutator.mul_nonneg_of_nonneg` from **Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator** (`ARR-2026-7V8XVAWJ618FDAKZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L23-L24

theorem FiniteFreeAnticommutator.mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
