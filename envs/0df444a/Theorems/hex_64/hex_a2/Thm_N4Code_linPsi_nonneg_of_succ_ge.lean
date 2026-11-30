-- Prove2me | Theorems.hex_64.hex_a2.Thm_N4Code_linPsi_nonneg_of_succ_ge
-- name    : N4Code.linPsi_nonneg_of_succ_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:46.887974+00:00
-- url     : https://prove2.me/theorems/64a2d028-c977-4b26-a9f8-2685d127aa7f
-- title:
--   N4 Code: lin Psi nonneg of succ ge
-- statement:
--   If every pointwise difference is nonnegative, Ψ_d ≥ 0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5640-L5650
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5640-L5650

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linPsi_nonneg_of_succ_ge {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ i : ℕ, i < d → linAlpha3 C t (i + 1) ≥ linAlpha5 C t i) :
    0 ≤ linPsi C t d := by sorry
