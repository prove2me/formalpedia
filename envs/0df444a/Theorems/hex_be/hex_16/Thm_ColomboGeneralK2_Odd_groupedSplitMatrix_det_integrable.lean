-- Prove2me | Theorems.hex_be.hex_16.Thm_ColomboGeneralK2_Odd_groupedSplitMatrix_det_integrable
-- name    : ColomboGeneralK2.Odd.groupedSplitMatrix_det_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:36:50.615506+00:00
-- url     : https://prove2.me/theorems/be16b7f8-6956-58f4-a69e-d41cb7d7ccb9
-- title:
--   Odd: grouped Split Matrix det integrable
-- statement:
--   The grouped Beta determinant is integrable on the labelled full domain.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L24-L36
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Endgame.lean#L24-L36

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

theorem ColomboGeneralK2.Odd.groupedSplitMatrix_det_integrable {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    Integrable (fun t : Fin m → Real ↦
      (groupedSplitMatrix r x t).det) (tupleVolume m) := by sorry
