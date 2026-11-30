-- Prove2me | Theorems.hex_d1.hex_2e.Thm_CompositionAlgebra_ip_exchange
-- name    : CompositionAlgebra.ip_exchange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:58:16.163233+00:00
-- url     : https://prove2.me/theorems/d12eb082-e1f9-4a7b-9aba-d3cea21ea036
-- title:
--   Composition Algebra: ip exchange
-- statement:
--   Third polarisation (the **exchange identity**):
--   `⟪x y, w z⟫ + ⟪w y, x z⟫ = 2 ⟪x, w⟫ ⟪y, z⟫`.
--
--   Almost everything in this file is a specialisation of this one identity.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L162-L169
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L162-L169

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

theorem CompositionAlgebra.ip_exchange (x y w z : C) :
    ip (x * y) (w * z) + ip (w * y) (x * z) = 2 * ip x w * ip y z := by sorry
