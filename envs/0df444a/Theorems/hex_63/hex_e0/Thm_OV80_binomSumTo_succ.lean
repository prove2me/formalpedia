-- Prove2me | Theorems.hex_63.hex_e0.Thm_OV80_binomSumTo_succ
-- name    : OV80.binomSumTo_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:12:27.863484+00:00
-- url     : https://prove2.me/theorems/63e029ca-cf06-56a2-8378-f7d33c19e0f8
-- title:
--   Binom Sum To succ (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.binomSumTo_succ` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L57-L68

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.binomSumTo_succ (n k : Nat) :
    binomSumTo (n + 1) (k + 1) = binomSumTo n k + binomSumTo n (k + 1) := by sorry
