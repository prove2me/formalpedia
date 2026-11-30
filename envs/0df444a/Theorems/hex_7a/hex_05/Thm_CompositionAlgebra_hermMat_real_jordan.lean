-- Prove2me | Theorems.hex_7a.hex_05.Thm_CompositionAlgebra_hermMat_real_jordan
-- name    : CompositionAlgebra.hermMat_real_jordan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:50.866839+00:00
-- url     : https://prove2.me/theorems/7a05e9ce-d27a-4ac4-820f-8c15f5ee236a
-- title:
--   Composition Algebra: herm Mat real jordan
-- statement:
--   **The Jordan identity on `H_n(ℝ)`**, every `n`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L508-L510
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L508-L510

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion

theorem CompositionAlgebra.hermMat_real_jordan {n : ℕ} (A B : HermMat (Fin n) ℝ) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) := by sorry
