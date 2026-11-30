-- Prove2me | Theorems.hex_b0.hex_d0.Thm_ColomboGeneralK2_tupleOf_surjective_fiber
-- name    : ColomboGeneralK2.tupleOf_surjective_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:04.750953+00:00
-- url     : https://prove2.me/theorems/b0d0575b-1829-593a-848e-21e8dca1d9fa
-- title:
--   Colombo General K2: tuple Of surjective fiber
-- statement:
--   The Colombo General K2 construction uses the tuple Of surjective fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L117-L148
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L117-L148

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.tupleOf_surjective_fiber {m s : Nat} (S : LabelSet m s) :
    Function.Surjective (fun σ : Equiv.Perm (Fin m) ↦
      (⟨tupleOf S σ, tupleImage_tupleOf S σ⟩ :
        {x : InjectiveTuple m s // tupleImage x = S})) := by sorry
