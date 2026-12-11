-- Prove2me | Theorems.hex_61.hex_69.Thm_OV80_pow2_lt_of_lt
-- name    : OV80.pow2_lt_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:13:02.739512+00:00
-- url     : https://prove2.me/theorems/61690452-aaec-52f7-8eaa-9874a3451722
-- title:
--   Pow2 lt of lt (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.pow2_lt_of_lt` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L196-L208

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.pow2_lt_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by sorry
