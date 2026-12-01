-- Prove2me | Theorems.hex_5a.hex_08.Thm_Plinko_scheme_correct
-- name    : Plinko.scheme_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:43.69361+00:00
-- url     : https://prove2.me/theorems/5a08c4c2-4e68-59ec-8cdc-cbf275ec735e
-- title:
--   Plinko is perfectly correct given correct inversion
-- statement:
--   Suppose the client's inversion algorithm is correct, $\mathrm{inv}(\alpha,\beta)=\{j:\mathrm{off}(\alpha,j)=\beta\}$. Then for every database $D$, every number $n_r$ of regular hints, all block sets $P_j$, every streaming order that lists each entry exactly once, every sequence of queries and updates, and all client coins, the correctness game never fails: every query that returns a bit returns the current value of the queried entry.

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- Plinko is perfectly correct whenever the inversion algorithm is correct: for any block sets,
any number of regular hints, any streaming order that lists every entry exactly once, any
sequence of queries and updates, and any client coins, no query outputs a wrong bit. -/
theorem scheme_correct {c w h : ℕ} (O : Offsets c w h) (hO : O.Correct) (nr : ℕ)
    (P : Fin h → Finset (Fin c)) (D : DB c w) (order : List (Idx c w)) (hnd : order.Nodup)
    (hall : ∀ x, x ∈ order) (ops : List (Op c w h)) :
    corGame O D (hintInit O nr P D order) ops = false := by
  sorry

end Plinko
