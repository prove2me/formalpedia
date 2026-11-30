-- Prove2me | Theorems.hex_c9.hex_0c.Thm_CompositionAlgebra_hermMat_complex_jordan
-- name    : CompositionAlgebra.hermMat_complex_jordan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:07.602023+00:00
-- url     : https://prove2.me/theorems/c90cc82e-03d6-535e-9e63-dc17e64be170
-- title:
--   Composition Algebra: herm Mat complex jordan
-- statement:
--   **The Jordan identity on `H_n(ℂ)`**, every `n`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L513-L515
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L513-L515

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion

theorem CompositionAlgebra.hermMat_complex_jordan {n : ℕ} (A B : HermMat (Fin n) ℂ) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) := by sorry
