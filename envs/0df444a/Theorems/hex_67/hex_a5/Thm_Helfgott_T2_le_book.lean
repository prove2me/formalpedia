-- Prove2me | Theorems.hex_67.hex_a5.Thm_Helfgott_T2_le_book
-- name    : Helfgott.T2_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:44:52.271515+00:00
-- url     : https://prove2.me/theorems/67a5d64b-361d-5ee0-80f0-16a9872e75ee
-- title:
--   Helfgott.T2_le_book
-- statement:
--   For every real $S\ge 16$, the auxiliary function $T_2(S)=\tfrac14\int_1^S g_2(y)\,\frac{dy}{y}$ satisfies $T_2(S)\le 0.37273$. This is estimate (5.31) of Helfgott's book, obtained from direct computation for moderate $S$ together with a mean-square bound for $g_2$ beyond $10^4$ coming from Ramaré's bound on $\sum \mu(n)/n$.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs

open Real

namespace Helfgott

/-- **[H, (5.31)]**: `T₂(S) ≤ 0.37273` for `S ≥ 16`. -/
theorem T2_le_book {S : ℝ} (hS : 16 ≤ S) :
    TernaryGoldbach.MinorArcs.T2 S ≤ 0.37273 := by sorry

end Helfgott
