-- Prove2me | Theorems.hex_d3.hex_54.Thm_ColomboGeneralK2_tupleTerm_comp_perm
-- name    : ColomboGeneralK2.tupleTerm_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:10.391729+00:00
-- url     : https://prove2.me/theorems/d35404d0-5ccf-5f4c-bd8c-5b9b875bc17a
-- title:
--   Colombo General K2: tuple Term comp perm
-- statement:
--   The Colombo General K2 construction uses the tuple Term comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L154-L161
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L154-L161

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.tupleTerm_comp_perm {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R)
    (x : Fin m → Fin s) (σ : Equiv.Perm (Fin m)) :
    tupleTerm Z w (x ∘ σ) = tupleTerm Z w x := by sorry
