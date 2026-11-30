-- Prove2me | Theorems.hex_d4.hex_18.Thm_N4Code_fin4_univ
-- name    : N4Code.fin4_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:43:15.589538+00:00
-- url     : https://prove2.me/theorems/d41887ff-2086-5f7c-b7d8-b549526928e4
-- title:
--   N4 Code: fin4 univ
-- statement:
--   A column of value 3 is `col3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6829-L6832
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6829-L6832

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.fin4_univ : (Finset.univ : Finset (Fin 4)) =
    {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by sorry
