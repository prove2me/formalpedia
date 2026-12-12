-- Prove2me | Theorems.hex_a4.hex_f7.Thm_CernyMarkovCore_binom2_pascal
-- name    : CernyMarkovCore.binom2_pascal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:33:26.427691+00:00
-- url     : https://prove2.me/theorems/a4f7ab97-c053-5358-a560-7173a3f7c296
-- title:
--   Binom2 pascal (ARR-2026-7FP3C6DJXT93YRKE)
-- statement:
--   Formalized theorem `CernyMarkovCore.binom2_pascal` from **Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata** (`ARR-2026-7FP3C6DJXT93YRKE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L64-L73

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.binom2_pascal (g : Int) :
    binom2x2 (g + 1) - binom2x2 g = 2 * g := by sorry
