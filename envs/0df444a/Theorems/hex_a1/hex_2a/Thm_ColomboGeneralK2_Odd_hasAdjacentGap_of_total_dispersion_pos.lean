-- Prove2me | Theorems.hex_a1.hex_2a.Thm_ColomboGeneralK2_Odd_hasAdjacentGap_of_total_dispersion_pos
-- name    : ColomboGeneralK2.Odd.hasAdjacentGap_of_total_dispersion_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:30:30.965032+00:00
-- url     : https://prove2.me/theorems/a12a4d32-6d20-56eb-9962-d75235ec3f3a
-- title:
--   Odd: has Adjacent Gap of total dispersion pos
-- statement:
--   A positive total dispersion exposes a concrete row or column gap.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1134-L1143
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1134-L1143

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.hasAdjacentGap_of_total_dispersion_pos
    {k r c : Nat} (rows : Fin (k + 1) ↪o Fin r)
    (cols : Fin (k + 1) ↪o Fin c)
    (hdisp : 0 < embeddingDispersion rows + embeddingDispersion cols) :
    HasAdjacentGap rows ∨ HasAdjacentGap cols := by sorry
