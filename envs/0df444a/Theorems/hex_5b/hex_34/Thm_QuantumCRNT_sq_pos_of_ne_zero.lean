-- Prove2me | Theorems.hex_5b.hex_34.Thm_QuantumCRNT_sq_pos_of_ne_zero
-- name    : QuantumCRNT.sq_pos_of_ne_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:33:24.983344+00:00
-- url     : https://prove2.me/theorems/5b34b4ea-851f-5dea-a950-e74d5ddda885
-- title:
--   Sq pos of ne zero (ARR-2026-0F7TWRXXRA9NNBTB)
-- statement:
--   Formalized theorem `QuantumCRNT.sq_pos_of_ne_zero` from **Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mixing Speedup on Deficiency-Zero Rings, and Exact Horn-Jackson-Spohn Free-Energy Conversion** (`ARR-2026-0F7TWRXXRA9NNBTB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L36-L39

theorem QuantumCRNT.sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by sorry
