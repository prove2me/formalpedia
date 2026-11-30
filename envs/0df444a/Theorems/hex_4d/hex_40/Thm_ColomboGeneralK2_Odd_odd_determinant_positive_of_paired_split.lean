-- Prove2me | Theorems.hex_4d.hex_40.Thm_ColomboGeneralK2_Odd_odd_determinant_positive_of_paired_split
-- name    : ColomboGeneralK2.Odd.odd_determinant_positive_of_paired_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:08.929707+00:00
-- url     : https://prove2.me/theorems/4d40f67f-8d6a-5729-83ce-4d9bc512bbe8
-- title:
--   Odd: odd determinant positive of paired split
-- statement:
--   The odd power-difference determinant is strictly positive under the same
--   single paired-split input.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L80-L86
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L80-L86

import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.odd_determinant_positive_of_paired_split {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x)
    (hSplit : PairedSplitNonnegative r x) :
    0 < (powerDifference x (2 * r + 1)).det := by sorry
