-- Prove2me | Theorems.hex_5c.hex_e4.Thm_OV80_not_pow_v2Aux_succ_dvd
-- name    : OV80.not_pow_v2Aux_succ_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:13:22.585763+00:00
-- url     : https://prove2.me/theorems/5ce499ee-e821-5cf8-ade5-9b601b56d169
-- title:
--   Not pow v2 Aux succ dvd (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.not_pow_v2Aux_succ_dvd` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L266-L301

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.not_pow_v2Aux_succ_dvd (fuel n : Nat) (hn : n > 0) (hfuel : n ≤ fuel) :
    ¬ ((2 ^ (v2Aux fuel n + 1)) ∣ n) := by sorry
