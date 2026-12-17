-- Prove2me | Theorems.hex_ae.hex_1c.Thm_Sublemma_MSE_mse_2084716
-- name    : Sublemma.MSE.mse_2084716
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:14.119923+00:00
-- url     : https://prove2.me/theorems/ae1c622a-8b05-5f8a-8bb8-e75c4a2d9933
-- title:
--   Termwise formulas for the two hypergeometric series at k = 3
-- statement:
--   # Termwise formulas for the two hypergeometric series at k = 3
--
--   Source: https://math.stackexchange.com/questions/2084716
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We verify how the coefficients of A₃ and B₃ in the question give the two
--   displayed series. The recurrences are their successive term ratios at 4/27,
--   using the parameters shown in the question. The theorem concerns individual
--   terms starting at index zero.
-- source:
--   https://math.stackexchange.com/questions/2084716

import Mathlib
import Definitions.hex_2e.hex_f6.Def_Sublemma_Rem_mse_2084716

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_2084716 : ∀ n : ℕ,
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by sorry
end Sublemma.MSE
