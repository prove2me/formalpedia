-- Prove2me | Theorems.hex_62.hex_aa.Thm_QuantumEpidemiology_diff_sq
-- name    : QuantumEpidemiology.diff_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:17:57.296677+00:00
-- url     : https://prove2.me/theorems/62aacdef-5f13-5af3-aba9-84d8853ce996
-- title:
--   Diff sq (ARR-2026-00J5KCDCPB8E9BAN)
-- statement:
--   Formalized theorem `QuantumEpidemiology.diff_sq` from **Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-Wave Rabi Epidemics** (`ARR-2026-00J5KCDCPB8E9BAN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L50-L52

theorem QuantumEpidemiology.diff_sq (x y : Int) : x * x - y * y = (x - y) * (x + y) := by sorry
