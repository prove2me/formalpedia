-- Prove2me | Theorems.hex_72.hex_12.Thm_QuantumEpidemiology_mul_nonneg_int
-- name    : QuantumEpidemiology.mul_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:17:39.956205+00:00
-- url     : https://prove2.me/theorems/72124209-2a6d-5c17-b5e7-3eb36f7c5d9a
-- title:
--   Mul nonneg int (ARR-2026-00J5KCDCPB8E9BAN)
-- statement:
--   Formalized theorem `QuantumEpidemiology.mul_nonneg_int` from **Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-Wave Rabi Epidemics** (`ARR-2026-00J5KCDCPB8E9BAN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L42-L43

theorem QuantumEpidemiology.mul_nonneg_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
