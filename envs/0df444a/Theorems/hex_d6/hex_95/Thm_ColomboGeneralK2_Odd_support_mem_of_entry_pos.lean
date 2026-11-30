-- Prove2me | Theorems.hex_d6.hex_95.Thm_ColomboGeneralK2_Odd_support_mem_of_entry_pos
-- name    : ColomboGeneralK2.Odd.support_mem_of_entry_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:44.086283+00:00
-- url     : https://prove2.me/theorems/d695e918-0005-5f90-9b24-0262b7965dce
-- title:
--   Odd: support mem of entry pos
-- statement:
--   Strict positivity of an entry is equivalent to lying inside its declared
--   column interval; this is the converse direction not stored as a structure
--   field.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L22-L32
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L22-L32

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.support_mem_of_entry_pos {r c : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} (S : MonotoneColumnIntervalSupport A)
    {i : Fin r} {j : Fin c} (h : 0 < A i j) :
    S.lo j ≤ i ∧ i ≤ S.hi j := by sorry
