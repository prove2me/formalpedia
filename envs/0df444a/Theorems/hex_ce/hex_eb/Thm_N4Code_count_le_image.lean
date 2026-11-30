-- Prove2me | Theorems.hex_ce.hex_eb.Thm_N4Code_count_le_image
-- name    : N4Code.count_le_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:16.118877+00:00
-- url     : https://prove2.me/theorems/ceeb154f-6b8a-542a-91b6-02442ee23998
-- title:
--   N4 Code: count le image
-- statement:
--   The count of type `i` is at most the count of its image type.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8560-L8589
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8560-L8589

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_le_image {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6) (ti : Fin n) (hti : colVal (C ti) = i) :
    count C i ≤ count C' (actType ρ (f ti) i) := by sorry
