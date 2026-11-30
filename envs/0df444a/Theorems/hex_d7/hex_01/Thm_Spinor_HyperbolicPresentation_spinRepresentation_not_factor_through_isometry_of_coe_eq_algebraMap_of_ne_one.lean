-- Prove2me | Theorems.hex_d7.hex_01.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:07.532135+00:00
-- url     : https://prove2.me/theorems/d701f4cb-5dc1-5ece-9bf5-94abedce2802
-- title:
--   Hyperbolic Presentation: spin Representation not factor through isometry of coe eq algebra Map of ne one
-- statement:
--   A nontrivial scalar spin element obstructs factorization of the presented chosen-model spin
--   representation through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L447-L455
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L447-L455

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_31.hex_84.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
    [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
