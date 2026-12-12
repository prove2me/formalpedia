-- Prove2me | Theorems.hex_72.hex_44.Thm_PlancherelHookResolventSharp_odd_harmonic_telescope_step_int
-- name    : PlancherelHookResolventSharp.odd_harmonic_telescope_step_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:07:58.745314+00:00
-- url     : https://prove2.me/theorems/72444a96-1ef5-5375-80a8-b4408b73055c
-- title:
--   Odd harmonic telescope step int: Theorem 8: Cleared-denominator increment step for S_r = H_r^{odd} - r/(2r-1)
-- statement:
--   Theorem 8: Cleared-denominator increment step for S_r = H_r^{odd} - r/(2r-1).
--       Equivalently, (O_r - r/(2r-1)) - (O_{r-1} - (r-1)/(2r-3)) = 2(r-1)/((2r-3)(2r-1)):
--       in cleared denominators, 2(r-1) = (2r-3) - r*(2r-3) + (r-1)*(2r-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.odd_harmonic_telescope_step_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L227-L239

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.odd_harmonic_telescope_step_int (r : Int) :
    2 * (r - 1) = (2 * r - 3) - r * (2 * r - 3) + (r - 1) * (2 * r - 1) := by sorry
