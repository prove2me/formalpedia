-- Prove2me | Theorems.hex_8a.hex_63.Thm_CompositionAlgebra_jmul_jordan_of_assoc
-- name    : CompositionAlgebra.jmul_jordan_of_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:01.469051+00:00
-- url     : https://prove2.me/theorems/8a63d6d8-578b-47e9-a667-6481ba8e9bd8
-- title:
--   Composition Algebra: jmul jordan of assoc
-- statement:
--   **The Jordan identity** `(A ∘ B) ∘ (A ∘ A) = A ∘ (B ∘ (A ∘ A))` on `H_ι(C)`, for `C` an
--   associative composition algebra and `ι` any finite index type.
--
--   Proved by expanding both sides in the ambient matrix ring, where associativity is available;
--   this is the same argument the vendored `HermitianMat` layer runs over a field, freed of the
--   field hypothesis but *not* of the associativity hypothesis.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L398-L403
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L398-L403

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] {C : Type u} [Ring C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.jmul_jordan_of_assoc (A B : HermMat ι C) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) := by sorry
