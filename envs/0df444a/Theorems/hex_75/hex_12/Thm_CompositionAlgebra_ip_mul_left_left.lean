-- Prove2me | Theorems.hex_75.hex_12.Thm_CompositionAlgebra_ip_mul_left_left
-- name    : CompositionAlgebra.ip_mul_left_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:29.830199+00:00
-- url     : https://prove2.me/theorems/75123f5b-9c10-5e00-85cd-81e95bf1ce88
-- title:
--   Composition Algebra: ip mul left left
-- statement:
--   First polarisation: `⟪x y, x z⟫ = N x ⟪y, z⟫`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L147-L150
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L147-L150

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

theorem CompositionAlgebra.ip_mul_left_left (x y z : C) : ip (x * y) (x * z) = nf x * ip y z := by sorry
