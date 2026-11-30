-- Prove2me | Theorems.hex_59.hex_d3.Thm_Spinor_linearEquivSplitLeviSpinorNormHom_ker_eq_spin_image_subgroup
-- name    : Spinor.linearEquivSplitLeviSpinorNormHom_ker_eq_spin_image_subgroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:53.22754+00:00
-- url     : https://prove2.me/theorems/59d32750-51a1-546b-bad7-f7167d6edc63
-- title:
--   Spinor: linear Equiv Split Levi Spinor Norm Hom ker eq spin image subgroup
-- statement:
--   The split-Levi spinor-norm-facing kernel in linear coordinates is exactly the pulled-back
--   spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1480-L1487
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1480-L1487

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}

theorem Spinor.linearEquivSplitLeviSpinorNormHom_ker_eq_spin_image_subgroup
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    MonoidHom.ker (linearEquivSplitLeviSpinorNormHom (K := K) (W := W)) =
      linearEquivSpinImageSubgroup (K := K) (V := V) b i := by sorry
