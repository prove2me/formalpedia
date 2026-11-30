-- Prove2me | Theorems.hex_7a.hex_8e.Thm_Spinor_exists_evenHyperbolicCliffordParityProjector
-- name    : Spinor.exists_evenHyperbolicCliffordParityProjector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:48.907773+00:00
-- url     : https://prove2.me/theorems/7a8ea12a-b5e5-5fc3-910e-f0660d0324bd
-- title:
--   Spinor: exists even Hyperbolic Clifford Parity Projector
-- statement:
--   Transport the split parity projector to an explicit hyperbolic presentation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L562-L576
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L562-L576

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

theorem Spinor.exists_evenHyperbolicCliffordParityProjector [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    ∃ a : CliffordAlgebra.even Q,
      (∀ x : evenExteriorSubmodule (K := K) W,
        evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x = x) ∧
      ∀ x : oddExteriorSubmodule (K := K) W,
        oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x = 0 := by sorry
