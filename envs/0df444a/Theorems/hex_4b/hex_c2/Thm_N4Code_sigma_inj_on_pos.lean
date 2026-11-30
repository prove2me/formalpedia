-- Prove2me | Theorems.hex_4b.hex_c2.Thm_N4Code_sigma_inj_on_pos
-- name    : N4Code.sigma_inj_on_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:17.270031+00:00
-- url     : https://prove2.me/theorems/4bc2bd5b-4bd9-4792-b277-e8462cf2a851
-- title:
--   N4 Code: sigma inj on pos
-- statement:
--   The image types of distinct positive types are distinct.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8592-L8750
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8592-L8750

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.sigma_inj_on_pos {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i j : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6) (hj : j = 3 ∨ j = 5 ∨ j = 6)
    (ti tj : Fin n) (hti : colVal (C ti) = i) (htj : colVal (C tj) = j)
    (hne : i ≠ j) : actType ρ (f ti) i ≠ actType ρ (f tj) j := by sorry
