-- Prove2me | Theorems.hex_c1.hex_1d.Thm_P06OrderTheorem
-- name    : P06OrderTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:12:45.709517+00:00
-- url     : https://prove2.me/theorems/c11d01a5-8af5-5e48-8734-4c3c36c1f629
-- title:
--   Linear versus exponential pair counts for pure elimination of the same CNF
-- statement:
--   For every $n\ge2$ let the long clause be the disjunction of all $x_i$ and at each index add $\neg x_i\lor a_i$, $\neg x_i\lor b_i$, $\neg a_i\lor\neg b_i$. This CNF is unsatisfiable without initial unit clauses or pure literals. Pure Davis–Putnam elimination in the order all a, all b, all x derives the empty clause in exactly $3n$ pairs. Starting with all x instead uses $2^{n+1}-2$ pairs in this prefix alone and leaves $2^n+n$ distinct clauses, including $2^n$ incomparable positive words.
-- source:
--   P06, pure elimination order comparison, 12 December 2026, 18:19 UTC.

import Definitions.hex_f6.hex_13.Def_P06OrderResult

theorem P06OrderTheorem : ∀ n, 2 ≤ n → ElimGadgets.Initial n ∧ ElimGadgets.Good n ∧ ElimGadgets.Bad n := by sorry
