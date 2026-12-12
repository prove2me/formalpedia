-- Prove2me | Theorems.hex_6c.hex_dc.Thm_CernyMarkovCore_ratchet_critical_mean_poisson
-- name    : CernyMarkovCore.ratchet_critical_mean_poisson
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:54.535005+00:00
-- url     : https://prove2.me/theorems/6cdccf59-8f83-5154-9071-0bd548f01ce2
-- title:
--   Ratchet critical mean poisson: Theorem 15: Exact critical mean recursion for R_n at p = 1/2:
-- statement:
--   Theorem 15: Exact critical mean recursion for R_n at p = 1/2:
--       T_k = k*(2n - 1 - k) satisfies T_0 = 0, T_k = 1 + (1/2)T_{k-1} + (1/2)T_{k+1} (1 <= k <= n-2),
--       T_{n-1} = 1 + (1/2)T_{n-2} + (1/2)T_{n-1}, and T_{n-1} = n*(n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.ratchet_critical_mean_poisson` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L688-L703

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.ratchet_critical_mean_poisson (n k : Int) :
    let T := fun j => j * (2 * n - 1 - j)
    2 * T k = 2 + T (k - 1) + T (k + 1)
    ∧ 2 * T (n - 1) = 2 + T (n - 2) + T (n - 1)
    ∧ T (n - 1) = n * (n - 1) := by sorry
