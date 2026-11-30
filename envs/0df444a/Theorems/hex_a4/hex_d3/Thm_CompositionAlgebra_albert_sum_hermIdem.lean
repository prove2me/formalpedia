-- Prove2me | Theorems.hex_a4.hex_d3.Thm_CompositionAlgebra_albert_sum_hermIdem
-- name    : CompositionAlgebra.albert_sum_hermIdem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:26.373799+00:00
-- url     : https://prove2.me/theorems/a4d3794c-ec4f-4b68-9b82-52cfcc677d62
-- title:
--   Composition Algebra: albert sum herm Idem
-- statement:
--   `H_3(𝕆)`, the Albert-algebra carrier, exists through this construction, and its diagonal
--   frame sums to the unit.  ★ This is the octonionic case at rank three: the Jordan identity for it
--   is **not** available here — `jmul_jordan_of_assoc` assumes associativity — and is not proved
--   anywhere in this development.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L496-L498
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L496-L498

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion

theorem CompositionAlgebra.albert_sum_hermIdem :
    ∑ i : Fin 3, (hermIdem i : HermMat (Fin 3) Octonion) = hermOne := by sorry
