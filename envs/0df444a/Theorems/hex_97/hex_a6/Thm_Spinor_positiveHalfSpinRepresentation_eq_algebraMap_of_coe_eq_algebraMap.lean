-- Prove2me | Theorems.hex_97.hex_a6.Thm_Spinor_positiveHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- name    : Spinor.positiveHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:53.492106+00:00
-- url     : https://prove2.me/theorems/97a6529c-9784-5ba7-888f-38544e002ca7
-- title:
--   Spinor: positive Half Spin Representation eq algebra Map of coe eq algebra Map
-- statement:
--   Scalar spin elements act by the matching scalar on the canonical positive half-spin module.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2304-L2312
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2304-L2312

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.positiveHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    positiveHalfSpinRepresentation (K := K) Q hQ hsplit x =
      algebraMap K (Module.End K (positiveHalfSpinorModule (K := K) Q)) r := by sorry
