-- Prove2me | Theorems.hex_73.hex_8b.Thm_ColomboGeneralK2_completionMatrix_mul_normalizedShear
-- name    : ColomboGeneralK2.completionMatrix_mul_normalizedShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:06.843785+00:00
-- url     : https://prove2.me/theorems/738bd0ce-bcd7-41eb-b13d-dd4b44a9100f
-- title:
--   Colombo General K2: completion Matrix mul normalized Shear
-- statement:
--   The Colombo General K2 construction uses the completion Matrix mul normalized Shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L131-L144
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L131-L144

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.completionMatrix_mul_normalizedShear
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    completionMatrix C e * normalizedShear C =
      Matrix.fromBlocks 1 0
        (complementSelector e * Matrix.fromRows 1 0)
        (((normalizedKernel C).submatrix id (e ∘ Sum.inr)).transpose) := by sorry
