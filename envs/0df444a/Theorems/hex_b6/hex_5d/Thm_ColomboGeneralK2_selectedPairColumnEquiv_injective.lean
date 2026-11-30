-- Prove2me | Theorems.hex_b6.hex_5d.Thm_ColomboGeneralK2_selectedPairColumnEquiv_injective
-- name    : ColomboGeneralK2.selectedPairColumnEquiv_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:53.406073+00:00
-- url     : https://prove2.me/theorems/b65d4fd0-4739-557c-b919-51e46aeaf54a
-- title:
--   Colombo General K2: selected Pair Column Equiv injective
-- statement:
--   The Colombo General K2 construction uses the selected Pair Column Equiv injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L110-L112
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L110-L112

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]

theorem ColomboGeneralK2.selectedPairColumnEquiv_injective {m : Nat} (S : Finset I)
    (hs : S.card = m) : Function.Injective (selectedPairColumnEquiv S hs) := by sorry
