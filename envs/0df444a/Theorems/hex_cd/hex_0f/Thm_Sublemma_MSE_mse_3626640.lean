-- Prove2me | Theorems.hex_cd.hex_0f.Thm_Sublemma_MSE_mse_3626640
-- name    : Sublemma.MSE.mse_3626640
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:20.248479+00:00
-- url     : https://prove2.me/theorems/cd0faad7-afb6-5ebc-a036-70f6a15d99b9
-- title:
--   Five primitive Fermat–Catalan solutions
-- statement:
--   # Five primitive Fermat–Catalan solutions
--
--   Source: https://math.stackexchange.com/questions/3626640
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   The question lists five explicit large Fermat–Catalan solutions and asks how they were
--   found. We verify the five listed examples. Primitivity is expressed by pairwise
--   coprimality of the bases. The reciprocal exponent bound is cleared by multiplying by
--   the positive product of the three exponents.
-- source:
--   https://math.stackexchange.com/questions/3626640

import Mathlib
import Definitions.hex_9e.hex_5a.Def_Sublemma_Rem_mse_3626640

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_3626640 :
    IsSolution 33 1549034 15613 8 2 3 ∧
    IsSolution 1414 2213459 65 3 2 7 ∧
    IsSolution 9262 15312283 113 3 2 7 ∧
    IsSolution 17 76271 21063928 7 3 2 ∧
    IsSolution 43 96222 30042907 8 3 2 := by sorry
end Sublemma.MSE
