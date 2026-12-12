-- Prove2me | Theorems.hex_ae.hex_7b.Thm_PlancherelHookResolventSharp_inverse_square_bridge_step_int
-- name    : PlancherelHookResolventSharp.inverse_square_bridge_step_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:06:44.623902+00:00
-- url     : https://prove2.me/theorems/ae7b3754-7da8-51cd-8136-d0da974aa095
-- title:
--   Inverse square bridge step int: Theorem 2: Exact inverse-square bridge algebraic core
-- statement:
--   Theorem 2: Exact inverse-square bridge algebraic core.
--       From 2*m * w_m = (m + 1) * a_m, decomposing (m + 1) = m + 1 yields
--       2*n*(W_n - W_{n-1}) = (n + 1)*F_n - n*F_{n-1} from the binomial-transform step
--       2 * m * comb(n-1, m-1) = 2 * n * comb(n-1, m-1) ... cleared-denominator identity:
--       (n + 1) * comb_n - n * comb_nm1 = (m + 1) * comb_diff when n * comb_diff = m * comb_n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.inverse_square_bridge_step_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L29-L42

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.inverse_square_bridge_step_int (n m cn cnm1 cdiff : Int)
    (hdiff : cdiff = cn - cnm1)
    (habsorb : n * cdiff = m * cn) :
    (n + 1) * cn - n * cnm1 = (m + 1) * cn := by sorry
