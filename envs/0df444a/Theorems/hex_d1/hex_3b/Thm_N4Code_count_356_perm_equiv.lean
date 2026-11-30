-- Prove2me | Theorems.hex_d1.hex_3b.Thm_N4Code_count_356_perm_equiv
-- name    : N4Code.count_356_perm_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:47.728921+00:00
-- url     : https://prove2.me/theorems/d13b21d1-9d86-43c3-a502-e8baec2446b4
-- title:
--   N4 Code: count 356 perm equiv
-- statement:
--   `thm:linearopt` (Theorem 2) C0-case engine: equivalence between linear codes preserves
--   the counts of types 3, 5, 6 up to a permutation of the three types.  (The
--   equivalence map is a row permutation `ρ` with per-column flips; linearity of
--   both codes forces the flip pattern to be constant on each type and the induced
--   action on the two-bit columns {3,5,6} is a permutation.)
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8870-L9398
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8870-L9398

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_356_perm_equiv {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') :
    (count C 3, count C 5, count C 6) = (count C' 3, count C' 5, count C' 6) ∨
      (count C 3, count C 5, count C 6) = (count C' 5, count C' 3, count C' 6) ∨
      (count C 3, count C 5, count C 6) = (count C' 6, count C' 5, count C' 3) ∨
      (count C 3, count C 5, count C 6) = (count C' 5, count C' 6, count C' 3) ∨
      (count C 3, count C 5, count C 6) = (count C' 6, count C' 3, count C' 5) ∨
      (count C 3, count C 5, count C 6) = (count C' 3, count C' 6, count C' 5) := by sorry
