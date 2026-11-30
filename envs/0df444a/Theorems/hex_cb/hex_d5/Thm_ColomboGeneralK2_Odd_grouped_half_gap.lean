-- Prove2me | Theorems.hex_cb.hex_d5.Thm_ColomboGeneralK2_Odd_grouped_half_gap
-- name    : ColomboGeneralK2.Odd.grouped_half_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:36:11.493641+00:00
-- url     : https://prove2.me/theorems/cbd570dc-1b86-4752-9cd8-65bdd1ef915a
-- title:
--   Odd: grouped half gap
-- statement:
--   The two grouped halves of a strictly increasing row tuple have a strict
--   gap between their extreme entries.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L70-L80
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L70-L80

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.grouped_half_gap {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    x (groupedColumnEquiv m (Sum.inl (lastIndex hm))) <
      x (groupedColumnEquiv m (Sum.inr (firstIndex hm))) := by sorry
