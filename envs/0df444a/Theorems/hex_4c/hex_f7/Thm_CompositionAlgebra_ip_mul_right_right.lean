-- Prove2me | Theorems.hex_4c.hex_f7.Thm_CompositionAlgebra_ip_mul_right_right
-- name    : CompositionAlgebra.ip_mul_right_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:19.809811+00:00
-- url     : https://prove2.me/theorems/4cf75a69-057a-437d-b504-5d1e2698b45b
-- title:
--   Composition Algebra: ip mul right right
-- statement:
--   Second polarisation: `⟪x z, y z⟫ = ⟪x, y⟫ N z`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L153-L156
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L153-L156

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

theorem CompositionAlgebra.ip_mul_right_right (x y z : C) : ip (x * z) (y * z) = ip x y * nf z := by sorry
