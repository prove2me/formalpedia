-- Prove2me | Theorems.hex_8d.hex_a2.Thm_OV80_v2_add_of_pow_dvd
-- name    : OV80.v2_add_of_pow_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:14:57.288652+00:00
-- url     : https://prove2.me/theorems/8da2c10e-9390-5396-b80e-5eaadd684d6b
-- title:
--   V2 add of pow dvd (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.v2_add_of_pow_dvd` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L331-L343

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.v2_add_of_pow_dvd (a d e : Nat) (hd : d > 0) (hdlt : d < 2 ^ e) (hdvd : 2 ^ e ∣ a) :
    v2 (a + d) = v2 d := by sorry
