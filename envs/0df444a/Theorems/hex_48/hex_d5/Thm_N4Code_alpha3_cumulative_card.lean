-- Prove2me | Theorems.hex_48.hex_d5.Thm_N4Code_alpha3_cumulative_card
-- name    : N4Code.alpha3_cumulative_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:59:05.058391+00:00
-- url     : https://prove2.me/theorems/48d56c21-fd9f-4ad9-8a8a-4e982d4bbba7
-- title:
--   N4 Code: alpha3 cumulative card
-- statement:
--   The cumulative Σ_{i=1..d} α³(i) counts the Y3 words with dCode in
--   [1, d].
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4501-L4534
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4501-L4534

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha3_cumulative_card {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) =
      (Finset.univ.filter fun y : Word n => Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ d).card := by sorry
