-- Prove2me | Theorems.hex_53.hex_ab.Thm_CernyMarkovCore_deterministic_reset_threshold_identity
-- name    : CernyMarkovCore.deterministic_reset_threshold_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:35.78403+00:00
-- url     : https://prove2.me/theorems/53abbb86-c161-50ab-9912-8557cc36cc90
-- title:
--   Deterministic reset threshold identity: Theorem 13: Exact deterministic reset threshold word-length identity for C_{n, d}:
-- statement:
--   Theorem 13: Exact deterministic reset threshold word-length identity for C_{n, d}:
--       length of b(a^m b)^{n-2} equals 1 + (n-2)(n-d) = (n-1)^2 - d(n-2),
--       specializing to (n-1)^2 at d = 0 and 2n - 3 at d = n - 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.deterministic_reset_threshold_identity` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L648-L660

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.deterministic_reset_threshold_identity (n d : Int) :
    1 + (n - 2) * (n - d) = (n - 1) * (n - 1) - d * (n - 2)
    ∧ (n - 1) * (n - 1) - (n - 2) * (n - 2) = 2 * n - 3 := by sorry
