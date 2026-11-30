-- Prove2me | Theorems.hex_ca.hex_bf.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- name    : Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:41.668149+00:00
-- url     : https://prove2.me/theorems/cabf20ea-6cea-5647-9976-08ccaf486981
-- title:
--   Hyperbolic Presentation: spin Representation not factor through isometry of exists quadratic eq neg one
-- statement:
--   If the quadratic form represents `-1`, then the presented chosen-model spin representation does
--   not factor through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L473-L490
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L473-L490

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_c4.hex_5c.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
    [FiniteDimensional K V] (P : HyperbolicPresentation Q) (hQ : ∃ v : V, Q v = -1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
