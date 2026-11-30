-- Prove2me | Theorems.hex_4f.hex_ab.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
-- name    : Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:17.679714+00:00
-- url     : https://prove2.me/theorems/4fab37d5-9cc7-559e-bb56-5cfd6064349d
-- title:
--   Hyperbolic Presentation: positive Chiral Spin Representation not factor through isometry of kernel witness
-- statement:
--   Any kernel witness with nontrivial action on the positive-chiral half obstructs factorization
--   through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L937-L953
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L937-L953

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
omit [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
    (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hker : spinIsometryRepresentation (Q := Q) x = 1)
    (hspin : P.positiveChiralSpinRepresentation x ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.positiveChiralSpinorModule,
        P.positiveChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
