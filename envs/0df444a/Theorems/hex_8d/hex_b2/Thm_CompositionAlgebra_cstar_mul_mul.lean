-- Prove2me | Theorems.hex_8d.hex_b2.Thm_CompositionAlgebra_cstar_mul_mul
-- name    : CompositionAlgebra.cstar_mul_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:56:35.249564+00:00
-- url     : https://prove2.me/theorems/8db21595-fd79-45dc-878c-406cd013a614
-- title:
--   Composition Algebra: cstar mul mul
-- statement:
--   `x* (x y) = N x • y`. Immediate from left alternativity and `sq_eq`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L66-L71
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L66-L71

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
omit [Nontrivial C]

theorem CompositionAlgebra.cstar_mul_mul (x y : C) : cstar x * (x * y) = (nf x) • y := by sorry
