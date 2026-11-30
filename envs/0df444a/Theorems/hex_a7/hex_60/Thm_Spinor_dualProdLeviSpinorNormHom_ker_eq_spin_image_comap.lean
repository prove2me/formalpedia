-- Prove2me | Theorems.hex_a7.hex_60.Thm_Spinor_dualProdLeviSpinorNormHom_ker_eq_spin_image_comap
-- name    : Spinor.dualProdLeviSpinorNormHom_ker_eq_spin_image_comap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:57.753973+00:00
-- url     : https://prove2.me/theorems/a760270e-9a13-5189-b808-6b0e79321f8c
-- title:
--   Spinor: dual Prod Levi Spinor Norm Hom ker eq spin image comap
-- statement:
--   The split-Levi spinor-norm-facing kernel on the canonical split Levi is exactly the spin
--   image pulled back to that Levi subgroup.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1682-L1692
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1682-L1692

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

theorem Spinor.dualProdLeviSpinorNormHom_ker_eq_spin_image_comap
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    MonoidHom.ker (dualProdLeviSpinorNormHom (K := K) (W := W)) =
      Subgroup.comap (dualProdLeviSubgroup (K := K) (W := W)).subtype
        (MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W))) := by sorry
