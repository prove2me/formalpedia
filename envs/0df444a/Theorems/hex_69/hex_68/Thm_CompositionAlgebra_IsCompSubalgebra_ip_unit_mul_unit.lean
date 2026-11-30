-- Prove2me | Theorems.hex_69.hex_68.Thm_CompositionAlgebra_IsCompSubalgebra_ip_unit_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.ip_unit_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:21.706901+00:00
-- url     : https://prove2.me/theorems/6968ce0e-6b85-4ed4-af9b-df2e377e42e6
-- title:
--   Is Comp Subalgebra: ip unit mul unit
-- statement:
--   `⟪u, b u⟫ = ⟪1, b⟫`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L190-L194
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L190-L194

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
include hnu
omit [Nontrivial C] hA hu

theorem CompositionAlgebra.IsCompSubalgebra.ip_unit_mul_unit (b : C) : ip u (b * u) = ip 1 b := by sorry
