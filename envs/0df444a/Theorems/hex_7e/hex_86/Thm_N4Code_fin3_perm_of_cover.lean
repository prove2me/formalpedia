-- Prove2me | Theorems.hex_7e.hex_86.Thm_N4Code_fin3_perm_of_cover
-- name    : N4Code.fin3_perm_of_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:22.653414+00:00
-- url     : https://prove2.me/theorems/7e8625ab-a45d-464e-8013-36031e3d5afe
-- title:
--   N4 Code: fin3 perm of cover
-- statement:
--   Three distinct positions covering `Fin 3` give the position permutation
--   `0 ↦ t1`, `1 ↦ t2`, `2 ↦ t0`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8045-L8099
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8045-L8099

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.fin3_perm_of_cover {t0 t1 t2 : Fin 3}
    (hcover : ∀ u : Fin 3, u = t1 ∨ u = t2 ∨ u = t0)
    (h12 : t1 ≠ t2) (h01 : t1 ≠ t0) (h02 : t2 ≠ t0) :
    ∃ p : Equiv (Fin 3) (Fin 3), p 0 = t1 ∧ p 1 = t2 ∧ p 2 = t0 := by sorry
