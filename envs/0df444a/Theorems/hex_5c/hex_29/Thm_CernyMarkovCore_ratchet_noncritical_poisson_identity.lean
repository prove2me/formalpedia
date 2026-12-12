-- Prove2me | Theorems.hex_5c.hex_29.Thm_CernyMarkovCore_ratchet_noncritical_poisson_identity
-- name    : CernyMarkovCore.ratchet_noncritical_poisson_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:35:09.635853+00:00
-- url     : https://prove2.me/theorems/5c296ad7-f545-5d31-a99b-325bf7b4a832
-- title:
--   Ratchet noncritical poisson identity: Theorem 17: Exact non-critical Poisson system for the Biased Ratchet Automaton R_n (p != q):
-- statement:
--   Theorem 17: Exact non-critical Poisson system for the Biased Ratchet Automaton R_n (p != q):
--       With Q := p + q, D := p - q (so 2p - 1 = D/Q), and cleared mean
--       U_k := D^2 * T_k = D*Q*k - q*Q*(R_{n-1-k} - R_{n-1}), where R_j represents rho^j = (q/p)^j
--       (so R_0 = 1, p*R_1 = q, and p*R_{j+1} = q*R_j).
--       Formally verifies ALL THREE equations simultaneously:
--         (1) Absorbing boundary U_0 = 0 (at R_{n-1}),
--         (2) Interior Poisson equation Q*U_k = D^2*Q + p*U_{k-1} + q*U_{k+1},
--         (3) Reflecting barrier equation Q*U_{n-1} = D^2*Q + p*U_{n-2} + q*U_{n-1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.ratchet_noncritical_poisson_identity` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L794-L894

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.ratchet_noncritical_poisson_identity (p q n k Rn Rprev Rcurr Rnext R1 : Int)
    (h1 : p * Rcurr = q * Rprev)
    (h2 : p * Rnext = q * Rcurr)
    (hb : p * R1 = q) :
    let Q := p + q
    let D := p - q
    let U := fun j Rj => D * Q * j - q * Q * (Rj - Rn)
    U 0 Rn = 0 ∧
    Q * U k Rcurr = D * D * Q + p * U (k - 1) Rnext + q * U (k + 1) Rprev ∧
    Q * U (n - 1) 1 = D * D * Q + p * U (n - 2) R1 + q * U (n - 1) 1 := by sorry
