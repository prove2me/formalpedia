-- Prove2me | Theorems.hex_70.hex_85.Thm_Spinor_hyperbolicSpinRepresentationOfIsCompl_mem_evenExteriorSubmodule
-- name    : Spinor.hyperbolicSpinRepresentationOfIsCompl_mem_evenExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:41.028141+00:00
-- url     : https://prove2.me/theorems/7085cd1b-bf08-5830-83fe-c416848ce6a1
-- title:
--   Spinor: hyperbolic Spin Representation Of Is Compl mem even Exterior Submodule
-- statement:
--   The split-data ambient spin action preserves the even half of `⋀W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L773-L784
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L773-L784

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

theorem Spinor.hyperbolicSpinRepresentationOfIsCompl_mem_evenExteriorSubmodule
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U)
    {g : spinGroup Q} {x : IsotropicExteriorModel (K := K) W}
    (hx : x ∈ evenExteriorSubmodule (K := K) W) :
    hyperbolicSpinRepresentationOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
      hQ hW hsplit hWU g x ∈ evenExteriorSubmodule (K := K) W := by sorry
