-- Prove2me | Theorems.hex_94.hex_9c.Thm_ColomboGeneralK2_canonicalTail_get
-- name    : ColomboGeneralK2.canonicalTail_get
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:20.442869+00:00
-- url     : https://prove2.me/theorems/949ccaea-02af-45e8-8a74-64ddf130c818
-- title:
--   Colombo General K2: canonical Tail get
-- statement:
--   The `k`th member of the successor tail is the row `k.succ`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L110-L115
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L110-L115

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]

theorem ColomboGeneralK2.canonicalTail_get (n : Nat) (k : Fin (2 * n + 1)) :
    (List.ofFn (fun row : Fin (2 * n + 1) ↦
      (Fin.succ row : Fin (2 * (n + 1))))).get
        ⟨k, by simpa only [List.length_ofFn] using k.isLt⟩ = Fin.succ k := by sorry
