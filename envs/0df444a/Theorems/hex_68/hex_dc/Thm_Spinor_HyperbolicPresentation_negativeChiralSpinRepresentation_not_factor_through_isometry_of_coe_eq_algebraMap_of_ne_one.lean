-- Prove2me | Theorems.hex_68.hex_dc.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:29.351226+00:00
-- url     : https://prove2.me/theorems/68dcf3e2-8573-5a7e-adb9-e22bd4271f3c
-- title:
--   Hyperbolic Presentation: negative Chiral Spin Representation not factor through isometry of coe eq algebra Map of ne one
-- statement:
--   In positive hyperbolic rank, a nontrivial scalar spin element obstructs factorization of the
--   negative half-spin representation through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L990-L998
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L990-L998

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

theorem Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.negativeChiralSpinorModule,
        P.negativeChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
