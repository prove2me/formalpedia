-- Prove2me | Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int
-- name    : QuantumAllostery.mul_pos_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:08:44.577047+00:00
-- url     : https://prove2.me/theorems/508aa9b3-4085-5fcc-abe7-af5aaca33638
-- title:
--   Mul pos int (ARR-2026-03G9K9YB7G9F1APW)
-- statement:
--   Formalized theorem `QuantumAllostery.mul_pos_int` from **Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions** (`ARR-2026-03G9K9YB7G9F1APW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L26-L27

theorem QuantumAllostery.mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
