-- Prove2me | Theorems.hex_bd.hex_dd.Thm_CompositionAlgebra_hermIdem_jmul_hermOff
-- name    : CompositionAlgebra.hermIdem_jmul_hermOff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:04.492077+00:00
-- url     : https://prove2.me/theorems/bddde41e-2b4e-4e52-a4de-76c50f42d085
-- title:
--   Composition Algebra: herm Idem jmul herm Off
-- statement:
--   **The Peirce-`½` relation.**  `pᵢ ∘ x_{ij} = ½ x_{ij}`: the off-diagonal elements at `(i, j)`
--   sit in the `½`-eigenspace of multiplication by `pᵢ`, which is what makes them the block `V_{ij}`
--   of the diagonal frame.  Proved with no associativity: the two matrix products each collapse to a
--   single `Matrix.single`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L359-L376
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L359-L376

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.hermIdem_jmul_hermOff {i j : ι} (hij : i ≠ j) (x : C) :
    jmul (hermIdem i) (hermOff hij x) = (2 : ℝ)⁻¹ • hermOff hij x := by sorry
