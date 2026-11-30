-- Prove2me | Theorems.hex_d3.hex_4b.Thm_N4Code_linPsi_pos_of_succ_gt
-- name    : N4Code.linPsi_pos_of_succ_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:46.322356+00:00
-- url     : https://prove2.me/theorems/d34bdb4f-eeca-4ecd-a172-37c5e9fbd1dd
-- title:
--   N4 Code: lin Psi pos of succ gt
-- statement:
--   If some pointwise difference is positive and all are nonnegative, Ψ_d > 0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5653-L5674
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5653-L5674

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linPsi_pos_of_succ_gt {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (i0 : ℕ) (hi0 : i0 < d)
    (hgt : linAlpha3 C t (i0 + 1) > linAlpha5 C t i0)
    (h : ∀ i : ℕ, i < d → linAlpha3 C t (i + 1) ≥ linAlpha5 C t i) :
    0 < linPsi C t d := by sorry
