-- Prove2me | Theorems.hex_56.hex_ce.Thm_Prove2MeLiang03123_exact_normalization
-- name    : Prove2MeLiang03123.exact_normalization
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:49:55.017562+00:00
-- url     : https://prove2.me/theorems/56ce2146-3ff5-50fe-a09d-d5c401995aba
-- title:
--   Exact normalization including the boundary and reachable prefixes
-- statement:
--   For any 0≤a≤b≤2 and any nonnegative smaller variable heap m and gap d, the outcome of (a,b,m,m+d) is unchanged after reducing m from threshold 19 and d from threshold 6, both modulo seven. [Original source](https://arxiv.org/pdf/2611.29198#page=13) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-03123-slice/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-03123-slice/AUDIT.md)
-- source:
--   Kai Liang, Open Problem 6.2, https://arxiv.org/pdf/2611.29198#page=13

import Definitions.hex_30.hex_88.Def_Prove2MeLiang03123

open Prove2MeLiang03123

open scoped BigOperators

theorem Prove2MeLiang03123.exact_normalization (a b m d : ℕ) (hab : a ≤ b) (hb : b ≤ 2) :
    winning [a,b,m,m+d] ↔
      winning [a,b,normalize 19 m,normalize 19 m+normalize 6 d] := by sorry
