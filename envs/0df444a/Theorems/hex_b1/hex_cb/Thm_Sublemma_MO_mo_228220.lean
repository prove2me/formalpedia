-- Prove2me | Theorems.hex_b1.hex_cb.Thm_Sublemma_MO_mo_228220
-- name    : Sublemma.MO.mo_228220
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:15.948477+00:00
-- url     : https://prove2.me/theorems/b1cbac71-cdb6-542b-be60-b833e42caeec
-- title:
--   Monotone self-maps of chains of size at most five
-- statement:
--   For $0\le n\le4$, the number of weakly increasing maps from $\{0,\ldots,n\}$ to itself is $\binom{2n+1}{n}$.
-- source:
--   https://mathoverflow.net/questions/228220

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_228220 : ∀ n ∈ Finset.range 5,
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
        (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n := by sorry
end Sublemma.MO
