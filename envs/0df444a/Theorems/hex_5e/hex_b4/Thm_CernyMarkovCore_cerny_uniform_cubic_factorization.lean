-- Prove2me | Theorems.hex_5e.hex_b4.Thm_CernyMarkovCore_cerny_uniform_cubic_factorization
-- name    : CernyMarkovCore.cerny_uniform_cubic_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:00.798876+00:00
-- url     : https://prove2.me/theorems/5eb49c3f-149a-54a4-81c0-36bd6e0a25aa
-- title:
--   Cerny uniform cubic factorization: Theorem 5: Exact cubic factorization of Cerny synchronization time at p = 1/2 (p = 1, Q = 2):
-- statement:
--   Theorem 5: Exact cubic factorization of Cerny synchronization time at p = 1/2 (p = 1, Q = 2):
--       3 * T_n(1/2) = 2 * (n - 1) * (n + 1) * (2 * n - 3), cleared as cernyFullNum6 n 1 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.cerny_uniform_cubic_factorization` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L276-L316

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.cerny_uniform_cubic_factorization (n : Int) :
    cernyFullNum6 n 1 2 = (n - 1) * (n + 1) * (2 * n - 3) * 2 := by sorry
