-- Prove2me | Theorems.hex_9c.hex_df.Thm_N4Code_noStrict_of_equal
-- name    : N4Code.noStrict_of_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:23:56.958134+00:00
-- url     : https://prove2.me/theorems/9cdfa744-af6e-5827-a224-52c0f0d6c7ba
-- title:
--   N4 Code: no Strict of equal
-- statement:
--   "No strictly better code" transports through λ-equality.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L984-L992
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L984-L992

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.noStrict_of_equal {n : ℕ} {D C : Code n} (hEq : UniversalEqual D C)
    (hno : ∀ E : Code n, UniversalStrictBetter E C → False) :
    ∀ E : Code n, UniversalStrictBetter E D → False := by sorry
