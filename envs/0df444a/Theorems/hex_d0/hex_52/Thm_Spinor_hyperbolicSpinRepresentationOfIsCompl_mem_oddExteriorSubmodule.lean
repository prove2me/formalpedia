-- Prove2me | Theorems.hex_d0.hex_52.Thm_Spinor_hyperbolicSpinRepresentationOfIsCompl_mem_oddExteriorSubmodule
-- name    : Spinor.hyperbolicSpinRepresentationOfIsCompl_mem_oddExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:43.050547+00:00
-- url     : https://prove2.me/theorems/d052ba6e-2081-55a0-9973-d84261e24df6
-- title:
--   Spinor: hyperbolic Spin Representation Of Is Compl mem odd Exterior Submodule
-- statement:
--   The split-data ambient spin action preserves the odd half of `⋀W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L787-L798
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L787-L798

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

theorem Spinor.hyperbolicSpinRepresentationOfIsCompl_mem_oddExteriorSubmodule
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U)
    {g : spinGroup Q} {x : IsotropicExteriorModel (K := K) W}
    (hx : x ∈ oddExteriorSubmodule (K := K) W) :
    hyperbolicSpinRepresentationOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
      hQ hW hsplit hWU g x ∈ oddExteriorSubmodule (K := K) W := by sorry
