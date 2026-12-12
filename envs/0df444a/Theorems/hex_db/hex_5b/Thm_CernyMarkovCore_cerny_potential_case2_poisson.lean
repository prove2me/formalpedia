-- Prove2me | Theorems.hex_db.hex_5b.Thm_CernyMarkovCore_cerny_potential_case2_poisson
-- name    : CernyMarkovCore.cerny_potential_case2_poisson
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:35:15.841461+00:00
-- url     : https://prove2.me/theorems/db5be7c9-5aa8-58c5-8aee-e07f9638a74c
-- title:
--   Cerny potential case2 poisson: Theorem 2 (Case 2): When n-1 in S, 0 not in S (rR = 0, g0 = rL + 1 >= 2, last internal gap gl >= 1)
-- statement:
--   Theorem 2 (Case 2): When n-1 in S, 0 not in S (rR = 0, g0 = rL + 1 >= 2, last internal gap gl >= 1).
--       Under a: internal gap sum changes by +(C(g0+1,3) - C(gl+1,3)), wrap gap becomes (0, gl-1).
--       Under b: internal gap sum changes by +(C(g0,3) - C(gl+1,3)), wrap gap becomes (0, gl).
--       The weighted drift p*Delta_a + q*Delta_b equals 6*p^2*q identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.cerny_potential_case2_poisson` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L117-L244

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.cerny_potential_case2_poisson (g0 gl p q : Int) :
    let Q := p + q
    let deltaA := (binom3x6 (g0 + 1) - binom3x6 (gl + 1)) * Q * Q
                  + cernyWrapPsi6 0 (gl - 1) p Q - cernyWrapPsi6 (g0 - 1) 0 p Q
    let deltaB := (binom3x6 g0 - binom3x6 (gl + 1)) * Q * Q
                  + cernyWrapPsi6 0 gl p Q - cernyWrapPsi6 (g0 - 1) 0 p Q
    p * deltaA + q * deltaB = 6 * p * p * q := by sorry
