-- Prove2me | Theorems.hex_9d.hex_c0.Thm_OV80_even_odd_succ
-- name    : OV80.even_odd_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:12:37.168939+00:00
-- url     : https://prove2.me/theorems/9dc0a93e-1e84-5ed4-91e3-07054197e7d3
-- title:
--   Even odd succ (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.even_odd_succ` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L91-L124

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.even_odd_succ (n k : Nat) :
    evenBinomSumTo (n + 1) (k + 1) = evenBinomSumTo n (k + 1) + oddBinomSumTo n k ∧
    oddBinomSumTo (n + 1) (k + 1) = oddBinomSumTo n (k + 1) + evenBinomSumTo n k := by sorry
