-- Prove2me | Theorems.hex_59.hex_37.Thm_CompositionAlgebra_hermMat_quaternion_jordan
-- name    : CompositionAlgebra.hermMat_quaternion_jordan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:52.534192+00:00
-- url     : https://prove2.me/theorems/593745ea-f0fd-5b31-bc56-2d95d17e2337
-- title:
--   Composition Algebra: herm Mat quaternion jordan
-- statement:
--   **The Jordan identity on `H_n(ℍ)`**, every `n` — including `n ≥ 4`, which is exactly where
--   the octonionic case fails and which is why this section's hypothesis is associativity of the
--   coefficients and not a bound on `n`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L520-L522
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L520-L522

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion

theorem CompositionAlgebra.hermMat_quaternion_jordan {n : ℕ} (A B : HermMat (Fin n) ℍ[ℝ]) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) := by sorry
