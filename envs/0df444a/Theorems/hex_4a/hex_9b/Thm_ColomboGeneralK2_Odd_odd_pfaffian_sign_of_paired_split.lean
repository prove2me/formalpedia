-- Prove2me | Theorems.hex_4a.hex_9b.Thm_ColomboGeneralK2_Odd_odd_pfaffian_sign_of_paired_split
-- name    : ColomboGeneralK2.Odd.odd_pfaffian_sign_of_paired_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:02.905271+00:00
-- url     : https://prove2.me/theorems/4a9b105b-7c73-51e1-8e7f-0e19b2c1b517
-- title:
--   Odd: odd pfaffian sign of paired split
-- statement:
--   The exact signed recursive Pfaffian is strictly positive, conditional
--   only on the paper's paired-split theorem argument.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L50-L69
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L50-L69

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

theorem ColomboGeneralK2.Odd.odd_pfaffian_sign_of_paired_split {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x)
    (hSplit : PairedSplitNonnegative r x) :
    0 < groupingSign m *
      recursivePf m (powerDifference x (2 * r + 1)) := by sorry
