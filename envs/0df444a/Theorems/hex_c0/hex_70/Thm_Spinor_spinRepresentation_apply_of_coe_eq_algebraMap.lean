-- Prove2me | Theorems.hex_c0.hex_70.Thm_Spinor_spinRepresentation_apply_of_coe_eq_algebraMap
-- name    : Spinor.spinRepresentation_apply_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:58:20.170109+00:00
-- url     : https://prove2.me/theorems/c070bf39-4737-5e5a-9569-bf7e4a0440ef
-- title:
--   Spinor: spin Representation apply of coe eq algebra Map
-- statement:
--   Pointwise form of `spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L80-L86
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L80-L86

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.spinRepresentation_apply_of_coe_eq_algebraMap (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r)
    (v : SpinorModule (R := R) (M := M) Q) :
    spinRepresentation Q x v = r • v := by sorry
