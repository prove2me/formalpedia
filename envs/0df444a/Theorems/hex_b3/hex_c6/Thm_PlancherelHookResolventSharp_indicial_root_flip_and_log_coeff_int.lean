-- Prove2me | Theorems.hex_b3.hex_c6.Thm_PlancherelHookResolventSharp_indicial_root_flip_and_log_coeff_int
-- name    : PlancherelHookResolventSharp.indicial_root_flip_and_log_coeff_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:08:33.680096+00:00
-- url     : https://prove2.me/theorems/b3c669f5-9504-58b6-99c3-ba0de061ffb1
-- title:
--   Indicial root flip and log coeff int: Theorem 11: Exact indicial-root flip from theta = +1/2 (r = 1) to theta = -1/2 (r = 2),
-- statement:
--   Theorem 11: Exact indicial-root flip from theta = +1/2 (r = 1) to theta = -1/2 (r = 2),
--       and universal -(1/4) log n coefficient matching RHS = 4 for BOTH r = 1 and r = 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.indicial_root_flip_and_log_coeff_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L520-L538

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.indicial_root_flip_and_log_coeff_int (theta_num : Int) :
    -- With theta = theta_num / 2 (cleared by multiplying by 1):
    -- r = 1 indicial: 32 * theta * (theta - 1) + 16 * theta = 8 * theta_num * (theta_num - 1)
    --   (vanishes at theta = 0 and theta = +1/2, i.e. theta_num = 1!)
    -- r = 2 indicial: -32 * theta * (theta - 1) - 48 * theta = -8 * theta_num * (theta_num + 1)
    --   (vanishes at theta = 0 and theta = -1/2, i.e. theta_num = -1: sqrt(n)-EXTINCTION!)
    -- Log coeff c = -1/4: r = 1 gives 32*(-1/4)*(-1) + 16*(-1/4) = +4;
    --                     r = 2 gives -32*(-1/4)*(-1) - 48*(-1/4) = +4!
    (8 * theta_num * (theta_num - 2) + 8 * theta_num = 8 * theta_num * (theta_num - 1)) ∧
    (-8 * theta_num * (theta_num - 2) - 24 * theta_num = -8 * theta_num * (theta_num + 1)) ∧
    (32 * (-1) * (-1) + 16 * (-1) = 4 * 4) ∧
    ((-32) * (-1) * (-1) - 48 * (-1) = 4 * 4) := by sorry
