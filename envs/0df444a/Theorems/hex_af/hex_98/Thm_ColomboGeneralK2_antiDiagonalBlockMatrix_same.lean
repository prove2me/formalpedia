-- Prove2me | Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
-- name    : ColomboGeneralK2.antiDiagonalBlockMatrix_same
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:46.379138+00:00
-- url     : https://prove2.me/theorems/af989008-acd6-59ad-91f5-5e090fea2f29
-- title:
--   Colombo General K2: anti Diagonal Block Matrix same
-- statement:
--   The Colombo General K2 construction uses the anti Diagonal Block Matrix same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L37-L40
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L37-L40

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.antiDiagonalBlockMatrix_same (w : I → R) (U : Finset I)
    (t : {t // t ∈ U}) (a b : Fin 2) :
    antiDiagonalBlockMatrix w U (t, a) (t, b) = skewPairBlock (w t.1) a b := by sorry
