-- Prove2me | Theorems.hex_98.hex_0b.Thm_N4Code_count0_le
-- name    : N4Code.count0_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:21.197847+00:00
-- url     : https://prove2.me/theorems/980b774c-fd0f-40b7-9cfa-fc46de91b2a0
-- title:
--   N4 Code: count0 le
-- statement:
--   The number of zero columns does not decrease along an equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8787-L8827
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8787-L8827

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count0_le {n : ℕ} {C C' : Code n} (_hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t)) :
    count C 0 ≤ count C' 0 := by sorry
