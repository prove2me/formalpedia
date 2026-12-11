-- Prove2me | Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int
-- name    : QuantumEpidemiology.mul_pos_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:17:45.761514+00:00
-- url     : https://prove2.me/theorems/4aba8bcc-446e-51e2-9f4d-67e3d7208a40
-- title:
--   Mul pos int (ARR-2026-00J5KCDCPB8E9BAN)
-- statement:
--   Formalized theorem `QuantumEpidemiology.mul_pos_int` from **Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-Wave Rabi Epidemics** (`ARR-2026-00J5KCDCPB8E9BAN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L45-L46

theorem QuantumEpidemiology.mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
