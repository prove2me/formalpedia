-- Prove2me | Theorems.hex_d2.hex_58.Thm_Spinor_spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- name    : Spinor.spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:58:20.499357+00:00
-- url     : https://prove2.me/theorems/d258a12d-2dab-5246-a2bd-d989baa8fa22
-- title:
--   Spinor: spin Representation eq algebra Map of coe eq algebra Map
-- statement:
--   If a spin element is a scalar in the Clifford algebra, then its spinor action is the matching
--   scalar endomorphism.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L72-L77
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean#L72-L77

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) :
    spinRepresentation Q x =
      algebraMap R (Module.End R (SpinorModule (R := R) (M := M) Q)) r := by sorry
