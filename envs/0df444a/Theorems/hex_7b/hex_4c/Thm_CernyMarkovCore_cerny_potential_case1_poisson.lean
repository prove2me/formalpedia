-- Prove2me | Theorems.hex_7b.hex_4c.Thm_CernyMarkovCore_cerny_potential_case1_poisson
-- name    : CernyMarkovCore.cerny_potential_case1_poisson
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:33:46.033454+00:00
-- url     : https://prove2.me/theorems/7b4c26c2-c55c-5c12-b46f-617a22b83a28
-- title:
--   Cerny potential case1 poisson: Theorem 1 (Case 1): When n-1 is not in S (rR >= 1), b fixes S while a shifts
-- statement:
--   Theorem 1 (Case 1): When n-1 is not in S (rR >= 1), b fixes S while a shifts
--       (rL, rR) -> (rL + 1, rR - 1). Cleared Poisson drop p*(Psi(a(S)) - Psi(S)) = 6*p^2*q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.cerny_potential_case1_poisson` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L82-L115

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.cerny_potential_case1_poisson (rL rR p q : Int) :
    let Q := p + q
    p * (cernyWrapPsi6 (rL + 1) (rR - 1) p Q - cernyWrapPsi6 rL rR p Q)
    = 6 * p * p * q := by sorry
