-- Prove2me | Theorems.hex_66.hex_f5.Thm_CernyMarkovCore_master_formula_reverse_pole_collapse
-- name    : CernyMarkovCore.master_formula_reverse_pole_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:24.080979+00:00
-- url     : https://prove2.me/theorems/66f50c9c-307a-5c8b-93aa-8886cd0f59d2
-- title:
--   Master formula reverse pole collapse: Theorem 9: Reverse-jump pole collapse at d = n - 2 (m = 1):
-- statement:
--   Theorem 9: Reverse-jump pole collapse at d = n - 2 (m = 1):
--       the Q^3 constant term vanishes identically, and masterPoly6 1 (n-2) p Q
--       factors cleanly with an overall factor of p!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.master_formula_reverse_pole_collapse` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L408-L443

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.master_formula_reverse_pole_collapse (n p Q : Int) :
    masterPoly6 1 (n - 2) p Q
    = p * (6 * (n - 2) * Q * Q + 3 * (binom2x2 (n - 1) + 2) * p * Q + binom3x6 n * p * p) := by sorry
