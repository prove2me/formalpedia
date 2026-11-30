-- Prove2me | Theorems.hex_b3.hex_d5.Thm_QuadraticMap_IsometryEquiv_mul_eq_trans
-- name    : QuadraticMap.IsometryEquiv.mul_eq_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:18.772254+00:00
-- url     : https://prove2.me/theorems/b3d57aeb-ef7b-5c8f-ad42-fa22885ee306
-- title:
--   Isometry Equiv: mul eq trans
-- statement:
--   The Isometry Equiv construction uses the mul eq trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L104-L104
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L104-L104

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open QuadraticMap
open QuadraticMap.IsometryEquiv
variable {R M N : Type*}
variable [CommSemiring R]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N]

theorem QuadraticMap.IsometryEquiv.mul_eq_trans {Q : QuadraticMap R M N} (f g : Q.IsometryEquiv Q) : f * g = g.trans f := by sorry
