-- Prove2me | Theorems.hex_61.hex_6e.Thm_N4Code_w5ArgY3_eq
-- name    : N4Code.w5ArgY3_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:54:54.693335+00:00
-- url     : https://prove2.me/theorems/616ead24-3435-4aa1-ac39-ba81fb901edc
-- title:
--   N4 Code: w5 Arg Y3 eq
-- statement:
--   `w5ArgY3 C w3` satisfies the Y3 B-case weight equation `eq:3yd4`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1404-L1414
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1404-L1414

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5ArgY3_eq {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5) :
    count C 3 + 2 * w5ArgY3 C w3 = count C 5 + 2 * w3 := by sorry
