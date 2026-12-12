-- Prove2me | Theorems.hex_8e.hex_97.Thm_CernyMarkovCore_palindromic_flux_swap_invariance
-- name    : CernyMarkovCore.palindromic_flux_swap_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:35:21.861643+00:00
-- url     : https://prove2.me/theorems/8e971d32-86a9-5710-af44-120b029d2425
-- title:
--   Palindromic flux swap invariance: Theorem 7: Specialization of adjacent_swap_invariance_identity directly to the
-- statement:
--   Theorem 7: Specialization of adjacent_swap_invariance_identity directly to the
--       exact weighted flux terms W(r) * Delta_r at adjacent indices x and x+1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.palindromic_flux_swap_invariance` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L351-L384

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.palindromic_flux_swap_invariance (n m x k p q : Int) :
    let Q := p + q
    let term := fun (r ar Mr : Int) =>
      if ar = 1 then
        (p * (n - r) + q * (m - 1 - Mr)) * (p * (r + 1) + q * (1 + Mr)) * Q
      else
        p * (p * (n - r) + q * (m - Mr)) * (p * (r + 1) + q * (1 + Mr))
    term x 0 k + term (x + 1) 1 k = term x 1 k + term (x + 1) 0 (k + 1) := by sorry
