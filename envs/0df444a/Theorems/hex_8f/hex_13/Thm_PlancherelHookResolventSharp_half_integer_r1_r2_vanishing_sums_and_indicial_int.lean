-- Prove2me | Theorems.hex_8f.hex_13.Thm_PlancherelHookResolventSharp_half_integer_r1_r2_vanishing_sums_and_indicial_int
-- name    : PlancherelHookResolventSharp.half_integer_r1_r2_vanishing_sums_and_indicial_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:08:27.492683+00:00
-- url     : https://prove2.me/theorems/8f1328bc-3d99-5c73-a141-700c7df3746c
-- title:
--   Half integer r1 r2 vanishing sums and indicial int: Theorem 10 (Universal for ALL n : Int):
-- statement:
--   Theorem 10 (Universal for ALL n : Int):
--       Vanishing coefficient sums of the order-4 recurrences L_{1/4} (r = 1)
--       and L_{9/4} (r = 2), plus exact Delta^0 = 0 and Delta^1/Delta^2 indicial laws!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.half_integer_r1_r2_vanishing_sums_and_indicial_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L500-L518

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.half_integer_r1_r2_vanishing_sums_and_indicial_int (n : Int) :
    -- (a) L_{1/4} coefficient sum == 0 identically for all n
    ((2*n^3 + 12*n^2 + 22*n + 12)
     + (-8*n^3 - 29*n^2 + 7*n + 66)
     + (12*n^3 + 47*n^2 + 8*n - 75)
     + (-8*n^3 - 55*n^2 - 141*n - 147)
     + (2*n^3 + 25*n^2 + 104*n + 144) = 0) ∧
    -- (b) L_{9/4} coefficient sum == 0 identically for all n
    ((-2*n^3 - 12*n^2 - 22*n - 12)
     + (8*n^3 + 31*n^2 + 3*n - 54)
     + (-12*n^3 - 53*n^2 - 12*n + 117)
     + (8*n^3 + 61*n^2 + 151*n + 125)
     + (-2*n^3 - 27*n^2 - 120*n - 176) = 0) ∧
    -- (c) L_Delta coefficient sum == -8 identically for all n
    ((-n^2 - 3*n - 2) + (3*n^2 - 4*n - 20) + (-3*n^2 + n + 5) + (n^2 + 6*n + 9) = -8) := by sorry
