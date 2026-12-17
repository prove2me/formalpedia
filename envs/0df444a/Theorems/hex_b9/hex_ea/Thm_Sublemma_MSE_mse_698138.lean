-- Prove2me | Theorems.hex_b9.hex_ea.Thm_Sublemma_MSE_mse_698138
-- name    : Sublemma.MSE.mse_698138
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.459125+00:00
-- url     : https://prove2.me/theorems/b9ea2ca5-b71f-53aa-bdf6-f9b0fa77363f
-- title:
--   Factor criterion for a twin prime pair
-- statement:
--   # Factor criterion for a twin prime pair
--
--   Source: https://math.stackexchange.com/questions/698138
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   For each positive k, the two integers 6k - 1 and 6k + 1 are prime
--   exactly when k avoids the four displayed forms with positive factors a and b.
--
--   Restatement: identical content to the original submission, with every binder of `main` moved after the
--   colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-- source:
--   https://math.stackexchange.com/questions/698138

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Sublemma_Rem_mse_698138

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_698138 : ∀ (k : ℤ), 0 < k →
    ((Prime (6*k-1) ∧ Prime (6*k+1)) ↔ ¬ excluded k) := by sorry
end Sublemma.MSE
