-- Prove2me | Theorems.hex_c8.hex_85.Thm_N4Code_flip_uniform
-- name    : N4Code.flip_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:15.744028+00:00
-- url     : https://prove2.me/theorems/c8858520-474e-545e-88ee-46b8b3a33750
-- title:
--   N4 Code: flip uniform
-- statement:
--   The flip pattern is constant on each column type 3, 5, 6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8453-L8557
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8453-L8557

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.flip_uniform {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6)
    {t₁ t₂ : Fin n} (ht1 : colVal (C t₁) = i) (ht2 : colVal (C t₂) = i) :
    f t₁ = f t₂ := by sorry
