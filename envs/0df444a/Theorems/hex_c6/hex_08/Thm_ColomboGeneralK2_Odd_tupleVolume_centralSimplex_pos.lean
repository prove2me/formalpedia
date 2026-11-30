-- Prove2me | Theorems.hex_c6.hex_08.Thm_ColomboGeneralK2_Odd_tupleVolume_centralSimplex_pos
-- name    : ColomboGeneralK2.Odd.tupleVolume_centralSimplex_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:56.180187+00:00
-- url     : https://prove2.me/theorems/c608a222-98d8-5cd5-b823-f880a6493a3d
-- title:
--   Odd: tuple Volume central Simplex pos
-- statement:
--   The central simplex has positive finite product Lebesgue measure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L135-L142
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L135-L142

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.tupleVolume_centralSimplex_pos {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    0 < tupleVolume m (centralSimplex x) := by sorry
