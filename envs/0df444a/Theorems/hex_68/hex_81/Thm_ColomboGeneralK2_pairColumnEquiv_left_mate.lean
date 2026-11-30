-- Prove2me | Theorems.hex_68.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_left_mate
-- name    : ColomboGeneralK2.pairColumnEquiv_left_mate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:21.110917+00:00
-- url     : https://prove2.me/theorems/68819286-02ab-5701-8382-fb5174daec61
-- title:
--   Colombo General K2: pair Column Equiv left mate
-- statement:
--   The Colombo General K2 construction uses the pair Column Equiv left mate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L210-L213
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L210-L213

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.pairColumnEquiv_left_mate {n : Nat} (h : Fin (n + 1)) :
    ((pairColumnEquiv (n + 1)) (h, 0)).succAbove (reducedPairCol h) =
      (pairColumnEquiv (n + 1)) (h, 1) := by sorry
