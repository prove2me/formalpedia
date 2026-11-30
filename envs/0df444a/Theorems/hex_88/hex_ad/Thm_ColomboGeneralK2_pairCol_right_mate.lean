-- Prove2me | Theorems.hex_88.hex_ad.Thm_ColomboGeneralK2_pairCol_right_mate
-- name    : ColomboGeneralK2.pairCol_right_mate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:09.458441+00:00
-- url     : https://prove2.me/theorems/88adc65a-046c-5616-a4b2-42c6b0eaf902
-- title:
--   Colombo General K2: pair Col right mate
-- statement:
--   The Colombo General K2 construction uses the pair Col right mate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L202-L208
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L202-L208

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.pairCol_right_mate {n : Nat} (h : Fin (n + 1)) :
    (pairCol (n + 1) h 1).succAbove (reducedPairCol h) = pairCol (n + 1) h 0 := by sorry
