-- Prove2me | Theorems.hex_94.hex_34.Thm_CompositionAlgebra_jmul_jordan_of_isCompIso
-- name    : CompositionAlgebra.jmul_jordan_of_isCompIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:17.910163+00:00
-- url     : https://prove2.me/theorems/9434aaec-c1b5-5f09-9c83-b033cdc7e82d
-- title:
--   Composition Algebra: jmul jordan of is Comp Iso
-- statement:
--   **The Jordan identity, transported.**  If `C` is merely *isomorphic* to an associative
--   composition algebra `D` — which is the form `hurwitz_classification` delivers, an
--   `f : C ≃ₗ[ℝ] ℝ / ℂ / ℍ / 𝕆` together with `IsCompIso f` — then `H_ι(C)` satisfies the Jordan
--   identity even though `C` itself carries only a `NonAssocRing` instance and no `Ring` one.  Three
--   of the classification's four branches land here; the fourth, `𝕆`, does not.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L467-L473
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L467-L473

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type w} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
variable {ι : Type v} [Fintype ι]

theorem CompositionAlgebra.jmul_jordan_of_isCompIso {D : Type w} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f)
    (A B : HermMat ι C) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) := by sorry
