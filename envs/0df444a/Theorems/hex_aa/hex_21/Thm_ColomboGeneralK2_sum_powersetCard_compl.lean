-- Prove2me | Theorems.hex_aa.hex_21.Thm_ColomboGeneralK2_sum_powersetCard_compl
-- name    : ColomboGeneralK2.sum_powersetCard_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:23.266154+00:00
-- url     : https://prove2.me/theorems/aa2151cf-c77e-5693-861d-3f44f812c7d6
-- title:
--   Colombo General K2: sum powerset Card compl
-- statement:
--   The Colombo General K2 construction uses the sum powerset Card compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/P4Complement.lean#L32-L48
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/P4Complement.lean#L32-L48

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
set_option autoImplicit true
open ColomboGeneralK2
variable {K : Type*} [Field K]

theorem ColomboGeneralK2.sum_powersetCard_compl {m : Nat}
    (f g : Finset (Fin (m + 2)) → K)
    (hfg : ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      f S = g Sᶜ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m, f S) =
      ∑ T ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2, g T := by sorry
