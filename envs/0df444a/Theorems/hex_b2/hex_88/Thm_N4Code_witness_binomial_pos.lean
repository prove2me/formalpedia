-- Prove2me | Theorems.hex_b2.hex_88.Thm_N4Code_witness_binomial_pos
-- name    : N4Code.witness_binomial_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:23.391065+00:00
-- url     : https://prove2.me/theorems/b288b1f7-0226-5b28-99be-68b0f5804d06
-- title:
--   N4 Code: witness binomial pos
-- statement:
--   The witness binomial is strictly positive: its |6| factor is
--   `C(|6|,|6|) = 1`, and its |3| and |5| factors are central binomials.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2353-L2453
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2353-L2453

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.witness_binomial_pos {n : ℕ} (C : Code n)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (_h35 : count C 3 ≤ count C 5)
    (_h6 : 2 ≤ count C 6) :
    0 < Nat.choose (count C 3) ((count C 6) / 2 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 5) (w5Arg C ((count C 6) / 2)) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + (count C 3 + count C 6) / 2) := by sorry
