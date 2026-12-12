-- Prove2me | Theorems.hex_ce.hex_91.Thm_CernyMarkovCore_cerny_potential_case3_poisson
-- name    : CernyMarkovCore.cerny_potential_case3_poisson
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:35:39.690459+00:00
-- url     : https://prove2.me/theorems/ce9120c1-ddf7-5195-9f81-b0a50265f9f4
-- title:
--   Cerny potential case3 poisson: Theorem 3 (Case 3): Merger step when n-1 in S and 0 in S (rL = rR = 0, g0 = 1)
-- statement:
--   Theorem 3 (Case 3): Merger step when n-1 in S and 0 in S (rL = rR = 0, g0 = 1).
--       Specializes Case 2 to g0 = 1 (since C(2,3)=C(1,3)=C(1,2)=0, covering both |S| >= 3
--       and |S| = 2 merging to singleton {0}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.cerny_potential_case3_poisson` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L246-L259

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.cerny_potential_case3_poisson (gl p q : Int) :
    let Q := p + q
    let deltaA := (-binom3x6 (gl + 1)) * Q * Q + cernyWrapPsi6 0 (gl - 1) p Q
    let deltaB := (-binom3x6 (gl + 1)) * Q * Q + cernyWrapPsi6 0 gl p Q
    p * deltaA + q * deltaB = 6 * p * p * q := by sorry
