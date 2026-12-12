-- Prove2me | Theorems.hex_b8.hex_d4.Thm_CernyMarkovCore_mul_nonneg_of_nonneg
-- name    : CernyMarkovCore.mul_nonneg_of_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:33:34.879611+00:00
-- url     : https://prove2.me/theorems/b8d448b4-9b24-5ad8-9534-9d1bd0c709c7
-- title:
--   Mul nonneg of nonneg (ARR-2026-7FP3C6DJXT93YRKE)
-- statement:
--   Formalized theorem `CernyMarkovCore.mul_nonneg_of_nonneg` from **Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata** (`ARR-2026-7FP3C6DJXT93YRKE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L75-L76

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
