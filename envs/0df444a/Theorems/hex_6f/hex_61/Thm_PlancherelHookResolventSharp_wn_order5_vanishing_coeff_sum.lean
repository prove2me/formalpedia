-- Prove2me | Theorems.hex_6f.hex_61.Thm_PlancherelHookResolventSharp_wn_order5_vanishing_coeff_sum
-- name    : PlancherelHookResolventSharp.wn_order5_vanishing_coeff_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:06:52.689123+00:00
-- url     : https://prove2.me/theorems/6f61e876-08c3-5fae-b4d7-10fbbd57b644
-- title:
--   Wn order5 vanishing coeff sum: Theorem 3: Order-5 inhomogeneous recurrence for W_n has identically vanishing
-- statement:
--   Theorem 3: Order-5 inhomogeneous recurrence for W_n has identically vanishing
--       polynomial coefficient sum sum_{j=0}^5 w_j(n) = 0 for ALL n : Int,
--       forcing the exact -(1/4) log n subleading term.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.wn_order5_vanishing_coeff_sum` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L44-L54

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.wn_order5_vanishing_coeff_sum (n : Int) :
    (-n^4 - 10*n^3 - 35*n^2 - 50*n - 24)
    + (5*n^4 + 44*n^3 + 121*n^2 + 94*n - 24)
    + (-10*n^4 - 92*n^3 - 255*n^2 - 131*n + 228)
    + (10*n^4 + 112*n^3 + 437*n^2 + 668*n + 288)
    + (-5*n^4 - 74*n^3 - 418*n^2 - 1081*n - 1093)
    + (n^4 + 20*n^3 + 150*n^2 + 500*n + 625) = 0 := by sorry
