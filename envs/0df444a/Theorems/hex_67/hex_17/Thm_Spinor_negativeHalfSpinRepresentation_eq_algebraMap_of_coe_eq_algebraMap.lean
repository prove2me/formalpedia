-- Prove2me | Theorems.hex_67.hex_17.Thm_Spinor_negativeHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- name    : Spinor.negativeHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:56.368201+00:00
-- url     : https://prove2.me/theorems/67171ac4-5542-5145-920c-1ab79a3c3590
-- title:
--   Spinor: negative Half Spin Representation eq algebra Map of coe eq algebra Map
-- statement:
--   Scalar spin elements act by the matching scalar on the canonical negative half-spin module.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2315-L2323
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2315-L2323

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

theorem Spinor.negativeHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    negativeHalfSpinRepresentation (K := K) Q hQ hsplit x =
      algebraMap K (Module.End K (negativeHalfSpinorModule (K := K) Q)) r := by sorry
