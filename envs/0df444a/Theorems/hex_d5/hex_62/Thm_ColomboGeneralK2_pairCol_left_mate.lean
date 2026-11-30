-- Prove2me | Theorems.hex_d5.hex_62.Thm_ColomboGeneralK2_pairCol_left_mate
-- name    : ColomboGeneralK2.pairCol_left_mate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:05.475257+00:00
-- url     : https://prove2.me/theorems/d5628569-ec5f-5014-b221-96a38a516ee8
-- title:
--   Colombo General K2: pair Col left mate
-- statement:
--   The Colombo General K2 construction uses the pair Col left mate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L193-L200
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L193-L200

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.pairCol_left_mate {n : Nat} (h : Fin (n + 1)) :
    (pairCol (n + 1) h 0).succAbove (reducedPairCol h) = pairCol (n + 1) h 1 := by sorry
