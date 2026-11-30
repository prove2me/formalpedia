-- Prove2me | Theorems.hex_b0.hex_a7.Thm_N4Code_W3Sum_eq_W3primeSum
-- name    : N4Code.W3Sum_eq_W3primeSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:01:58.560846+00:00
-- url     : https://prove2.me/theorems/b0a7ffb0-568d-54a5-a8e4-0de10deb407a
-- title:
--   N4 Code: W3 Sum eq W3prime Sum
-- statement:
--   The paper's reflection change of variables `φ(w3,w6) = (w6-r, w3+r)`
--   (with `r = (|6|-|3|)/2`) identifies `W3Sum` and `W3primeSum`.  The
--   pre-reflection `W3mem` and post-reflection `W3primeMem` are matched by
--   `W3mem_reflect_iff`, and the binomials match via `w5Arg_reflect`; `φ` is an
--   involution, so it is a bijection.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2036-L2156
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2036-L2156

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W3Sum_eq_W3primeSum {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (h35 : count C 3 ≤ count C 5) :
    W3Sum C d = W3primeSumWide C d := by sorry
