-- Prove2me | Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int
-- name    : QuantumCRNT.mul_pos_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:30:59.413467+00:00
-- url     : https://prove2.me/theorems/a3e2fcbe-0f68-5016-a9d8-1d5fa3449412
-- title:
--   Mul pos int (ARR-2026-0F7TWRXXRA9NNBTB)
-- statement:
--   Formalized theorem `QuantumCRNT.mul_pos_int` from **Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mixing Speedup on Deficiency-Zero Rings, and Exact Horn-Jackson-Spohn Free-Energy Conversion** (`ARR-2026-0F7TWRXXRA9NNBTB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L41-L42

theorem QuantumCRNT.mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
