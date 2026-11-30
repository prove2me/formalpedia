-- Prove2me | Theorems.hex_d2.hex_08.Thm_CompositionAlgebra_ip_mul_adj_left
-- name    : CompositionAlgebra.ip_mul_adj_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:10.149121+00:00
-- url     : https://prove2.me/theorems/d2082d29-765a-4373-82ba-96a338718e06
-- title:
--   Composition Algebra: ip mul adj left
-- statement:
--   `⟪x y, z⟫ = ⟪y, x* z⟫`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L229-L235
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L229-L235

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.ip_mul_adj_left (x y z : C) : ip (x * y) z = ip y (cstar x * z) := by sorry
