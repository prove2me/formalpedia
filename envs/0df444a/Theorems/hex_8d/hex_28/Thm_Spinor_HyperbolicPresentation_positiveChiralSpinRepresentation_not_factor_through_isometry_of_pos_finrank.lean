-- Prove2me | Theorems.hex_8d.hex_28.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
-- name    : Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:34.032329+00:00
-- url     : https://prove2.me/theorems/8d281afa-3f39-52b5-b21f-547be4eb957b
-- title:
--   Hyperbolic Presentation: positive Chiral Spin Representation not factor through isometry of pos finrank
-- statement:
--   Positive hyperbolic rank obstructs factoring the positive half-spin representation through the
--   ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1046-L1051
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1046-L1051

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
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.positiveChiralSpinorModule,
        P.positiveChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
