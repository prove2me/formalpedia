-- Prove2me | Theorems.hex_5a.hex_82.Thm_ConjDurParseval_parseval_finite
-- name    : ConjDurParseval.parseval_finite
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:08:06.067886+00:00
-- url     : https://prove2.me/theorems/5a82d33c-79ee-5725-8e38-0dd6b129b786
-- title:
--   Finite Parseval identity
-- statement:
--   ## Target
--
--   $\sum_t |f(t)|^2 = \frac{1}{n} \sum_j |\hat f_j|^2$ for every $n \ge 1$ and every $f$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval

namespace ConjDurParseval
theorem parseval_finite (n : Nat) [NeZero n] (hn : 1 ≤ n) (f : ZMod n → ℂ) :
    (∑ t : ZMod n, ‖f t‖ ^ 2) =
      (∑ j : ZMod n, ‖dft n f j.val‖ ^ 2) / n := by
  sorry
end ConjDurParseval
