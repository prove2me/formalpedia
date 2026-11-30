-- Prove2me | Theorems.hex_61.hex_28.Thm_ColomboGeneralK2_Odd_ordered_split_integral_nonnegative
-- name    : ColomboGeneralK2.Odd.ordered_split_integral_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:00.144133+00:00
-- url     : https://prove2.me/theorems/612865e1-d971-5260-8a6d-5f3bd15f94dc
-- title:
--   Odd: ordered split integral nonnegative
-- statement:
--   The explicit paired-split argument makes the ordered chamber integral
--   nonnegative after closing the split onto the diagonal.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L40-L46
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L40-L46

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

theorem ColomboGeneralK2.Odd.ordered_split_integral_nonnegative {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    OrderedSplitIntegralNonnegativeTarget r x := by sorry
