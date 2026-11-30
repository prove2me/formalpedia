-- Prove2me | Theorems.hex_4d.hex_72.Thm_NUS_multiset_card_le_two_cases
-- name    : NUS.multiset_card_le_two_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:34.181187+00:00
-- url     : https://prove2.me/theorems/4d722f35-70b3-5f81-9edb-1d774f9b16cf
-- title:
--   NUS: multiset card le two cases
-- statement:
--   The NUS construction uses the multiset card le two cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L167-L176
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L167-L176

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.multiset_card_le_two_cases {V : Type*} (ν : Multiset V) (hν : ν.card ≤ 2) :
    ν = 0 ∨ (∃ a, ν = {a}) ∨ ∃ a b, ν = {a, b} := by sorry
