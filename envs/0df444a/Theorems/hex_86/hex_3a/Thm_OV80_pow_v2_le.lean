-- Prove2me | Theorems.hex_86.hex_3a.Thm_OV80_pow_v2_le
-- name    : OV80.pow_v2_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:14:32.379783+00:00
-- url     : https://prove2.me/theorems/863a4d9b-1c64-59dc-88da-a744a26ffad9
-- title:
--   Pow v2 le (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.pow_v2_le` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L253-L254

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.pow_v2_le (n : Nat) (hn : n > 0) : 2 ^ v2 n ≤ n := by sorry
