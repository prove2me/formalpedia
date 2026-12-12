-- Prove2me | Theorems.hex_ab.hex_53.Thm_PlancherelHookResolventSharp_bufetov_extinction_partial_fraction_int
-- name    : PlancherelHookResolventSharp.bufetov_extinction_partial_fraction_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:07:46.983982+00:00
-- url     : https://prove2.me/theorems/ab53459e-4c90-5c01-be16-354a51bfef91
-- title:
--   Bufetov extinction partial fraction int: Theorem 6: Cleared-denominator Bufetov sqrt(n)-extinction partial-fraction identity
-- statement:
--   Theorem 6: Cleared-denominator Bufetov sqrt(n)-extinction partial-fraction identity.
--       For all integers h and a (e.g. a = 2r - 1 >= 3):
--       4 * h^2 * (a^2 - 1) = a^2 * (4 * h^2 - 1) - (4 * h^2 - a^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.bufetov_extinction_partial_fraction_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L207-L217

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.bufetov_extinction_partial_fraction_int (h a : Int) :
    4 * h^2 * (a^2 - 1) = a^2 * (4 * h^2 - 1) - (4 * h^2 - a^2) := by sorry
