-- Prove2me | Theorems.hex_c0.hex_66.Thm_CernyMarkovCore_binom3_pascal
-- name    : CernyMarkovCore.binom3_pascal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:33:17.371561+00:00
-- url     : https://prove2.me/theorems/c06630a0-36c9-510b-b312-ed95c2cf006b
-- title:
--   Binom3 pascal
-- statement:
--   ============================================================================ Private Helper Lemmas (Elementary Ring & Binomial Identities) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.binom3_pascal` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L52-L62

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.binom3_pascal (g : Int) :
    binom3x6 (g + 1) - binom3x6 g = 3 * binom2x2 g := by sorry
