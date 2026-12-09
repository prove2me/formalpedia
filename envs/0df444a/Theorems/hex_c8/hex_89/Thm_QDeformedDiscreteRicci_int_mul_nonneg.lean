-- Prove2me | Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
-- name    : QDeformedDiscreteRicci.int_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:04:43.981304+00:00
-- url     : https://prove2.me/theorems/c88950e8-fd6f-5cce-a74a-d6574bfc1b00
-- title:
--   Int mul nonneg: Helper: nonnegativity of product of nonnegative integers
-- statement:
--   Helper: nonnegativity of product of nonnegative integers
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.int_mul_nonneg` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L16-L17

theorem QDeformedDiscreteRicci.int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
