-- Prove2me | Theorems.hex_8d.hex_b1.Thm_OV80_binom_gt_zero
-- name    : OV80.binom_gt_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:12:17.686591+00:00
-- url     : https://prove2.me/theorems/8db1eefa-a859-58e1-9bbd-c510b5dcb6a1
-- title:
--   Binom gt zero (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.binom_gt_zero` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L40-L50

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by sorry
