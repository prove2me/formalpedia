-- Prove2me | Theorems.hex_5c.hex_d7.Thm_StrictReversal_strict_reversal_no_integer_cycle
-- name    : StrictReversal.strict_reversal_no_integer_cycle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-30T04:52:06.494169+00:00
-- url     : https://prove2.me/theorems/5cd76328-a5c0-5ca0-ab63-40325e00540f
-- title:
--   Palindrome and rotation obstruction for strict frozen-gap cycles
-- statement:
--   Let w = 1u2 be a word in the strict frozen-gap affine maps, with u palindromic. If the reversal of w is a cyclic rotation of w and the denominator defect D = 2^K − 3^p is positive, then D does not divide the chronological numerator of w. Thus the lap has no integral fixed point.
-- source:
--   https://github.com/xiangyazi24/collatz-frontier/blob/7b1849cd2f5680d026c611f2fe30ef510c27e886/research/dot/collatz-lean-elementary/r1/StrictReversal.lean

import Definitions.hex_c4.hex_2f.Def_StrictFrozenGapReversalData

namespace StrictReversal
theorem strict_reversal_no_integer_cycle (u : Word) (hpal : u.reverse = u)
    (hrot : Rot (framed u) (framed u).reverse) (hd : 0 < defect (framed u)) :
    ¬ defect (framed u) ∣ numerator (framed u) := by sorry
end StrictReversal
