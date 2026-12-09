-- Prove2me | Theorems.hex_64.hex_d8.Thm_ConjDurParseval_dft_zero
-- name    : ConjDurParseval.dft_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:07:51.576143+00:00
-- url     : https://prove2.me/theorems/64d8678e-b762-50c7-9a4b-3ad8cc14515b
-- title:
--   Dft Zero
-- statement:
--   Milestone `dft_zero` on the attack path toward the goal theorem `ConjDurParseval.parseval_finite`. ## Target
--
--   $\sum_t |f(t)|^2 = \frac{1}{n} \sum_j |\hat f_j|^2$ for every $n \ge 1$ and every $f$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval

namespace ConjDurParseval
theorem dft_zero (n : Nat) [NeZero n] (f : ZMod n → ℂ) :
    dft n f 0 = ∑ t : ZMod n, f t := by
  sorry
end ConjDurParseval
