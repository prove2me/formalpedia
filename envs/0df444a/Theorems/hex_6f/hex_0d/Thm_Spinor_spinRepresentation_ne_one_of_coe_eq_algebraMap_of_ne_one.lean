-- Prove2me | Theorems.hex_6f.hex_0d.Thm_Spinor_spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:58:20.50758+00:00
-- url     : https://prove2.me/theorems/6f0d0fd7-ccdc-50af-8a3f-ceb4538a72e1
-- title:
--   Spinor: spin Representation ne one of coe eq algebra Map of ne one
-- statement:
--   A nontrivial scalar spin element acts nontrivially in the spin representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L99-L115
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L99-L115

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    spinRepresentation Q x ≠ 1 := by sorry
