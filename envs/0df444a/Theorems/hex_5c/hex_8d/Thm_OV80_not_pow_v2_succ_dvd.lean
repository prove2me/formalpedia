-- Prove2me | Theorems.hex_5c.hex_8d.Thm_OV80_not_pow_v2_succ_dvd
-- name    : OV80.not_pow_v2_succ_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:14:20.67661+00:00
-- url     : https://prove2.me/theorems/5c8d52e6-4d8d-50ed-b3b0-32ac9a402f69
-- title:
--   Not pow v2 succ dvd (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.not_pow_v2_succ_dvd` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L303-L304

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.not_pow_v2_succ_dvd (n : Nat) (hn : n > 0) : ¬ ((2 ^ (v2 n + 1)) ∣ n) := by sorry
