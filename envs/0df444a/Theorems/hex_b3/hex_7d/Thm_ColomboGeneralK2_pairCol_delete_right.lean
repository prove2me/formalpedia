-- Prove2me | Theorems.hex_b3.hex_7d.Thm_ColomboGeneralK2_pairCol_delete_right
-- name    : ColomboGeneralK2.pairCol_delete_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:09.155653+00:00
-- url     : https://prove2.me/theorems/b37d4c07-52df-58b8-9665-c993413bdda9
-- title:
--   Colombo General K2: pair Col delete right
-- statement:
--   The Colombo General K2 construction uses the pair Col delete right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L147-L156
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L147-L156

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.pairCol_delete_right {n : Nat} (h : Fin (n + 1))
    (q : Fin n) (side : Fin 2) :
    (pairCol (n + 1) h 1).succAbove
        ((reducedPairCol h).succAbove (pairCol n q side)) =
      pairCol (n + 1) (h.succAbove q) side := by sorry
