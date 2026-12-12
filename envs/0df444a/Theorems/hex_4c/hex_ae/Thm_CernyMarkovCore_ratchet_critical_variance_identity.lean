-- Prove2me | Theorems.hex_4c.hex_ae.Thm_CernyMarkovCore_ratchet_critical_variance_identity
-- name    : CernyMarkovCore.ratchet_critical_variance_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:35:04.19308+00:00
-- url     : https://prove2.me/theorems/4caee3a5-ea72-5f65-8d64-dace811465f1
-- title:
--   Ratchet critical variance identity: Theorem 16: Exact critical variance telescoping identity for R_n at p = 1/2:
-- statement:
--   Theorem 16: Exact critical variance telescoping identity for R_n at p = 1/2:
--       Setting G(r) := 3 * Var(R_{r+1}; 1/2) = r*(r+1)*(2*r^2 + 2*r - 1) and
--       Vstep(r) := 2*r*(4*r^2 - 1), both first and second differences match the exact
--       compound-geometric increment 6 * (2*m - 1)^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.ratchet_critical_variance_identity` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L705-L792

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.ratchet_critical_variance_identity (m : Int) :
    let G := fun r => r * (r + 1) * (2 * r * r + 2 * r - 1)
    let Vstep := fun r => 2 * r * (4 * r * r - 1)
    G m - G (m - 1) = Vstep m
    ∧ Vstep m - Vstep (m - 1) = 6 * (2 * m - 1) * (2 * m - 1) := by sorry
