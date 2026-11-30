-- Prove2me | Theorems.hex_81.hex_88.Thm_ColomboGeneralK2_complementSelector_mul_kernelCols
-- name    : ColomboGeneralK2.complementSelector_mul_kernelCols
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:54.332134+00:00
-- url     : https://prove2.me/theorems/81886b89-2384-5110-941f-9a7351d72029
-- title:
--   Colombo General K2: complement Selector mul kernel Cols
-- statement:
--   The Colombo General K2 construction uses the complement Selector mul kernel Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L119-L129
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L119-L129

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.complementSelector_mul_kernelCols
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    complementSelector e * Matrix.fromRows C.transpose 1 =
      ((normalizedKernel C).submatrix id (e ∘ Sum.inr)).transpose := by sorry
