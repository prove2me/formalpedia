-- Prove2me | Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
-- name    : ColomboGeneralK2.sortedPairEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:32.872447+00:00
-- url     : https://prove2.me/theorems/cd57a619-0a1e-5d0a-b24f-68d96653abd4
-- title:
--   Colombo General K2: sorted Pair Equiv apply
-- statement:
--   The Colombo General K2 construction uses the sorted Pair Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L103-L107
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L103-L107

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.sortedPairEquiv_apply {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) (h : Fin m) :
    ((sortedPairEquiv S hs h : {x // x ∈ S}) : I) =
      (sortedPairVectorOfCard S hs).get h := by sorry

attribute [defeq] ColomboGeneralK2.sortedPairEquiv_apply
