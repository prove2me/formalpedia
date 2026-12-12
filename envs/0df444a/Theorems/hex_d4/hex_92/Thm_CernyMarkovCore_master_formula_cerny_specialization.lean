-- Prove2me | Theorems.hex_d4.hex_92.Thm_CernyMarkovCore_master_formula_cerny_specialization
-- name    : CernyMarkovCore.master_formula_cerny_specialization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:15.330327+00:00
-- url     : https://prove2.me/theorems/d49284c7-ab9c-596e-9b54-31f5124e7872
-- title:
--   Master formula cerny specialization: Theorem 8: Master formula specializes at d = 0 (m = n - 1) identically to Cerny's
-- statement:
--   Theorem 8: Master formula specializes at d = 0 (m = n - 1) identically to Cerny's
--       three-term binomial polynomial Q * cernyFullNum6 n p Q!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.master_formula_cerny_specialization` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L386-L406

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.master_formula_cerny_specialization (n p Q : Int) :
    masterPoly6 (n - 1) 0 p Q = Q * cernyFullNum6 n p Q := by sorry
