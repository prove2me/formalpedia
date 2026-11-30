-- Prove2me | Theorems.hex_5c.hex_6e.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:14.384512+00:00
-- url     : https://prove2.me/theorems/5c6e8e57-0a6b-5a90-9594-a3eb9271cdbd
-- title:
--   Hyperbolic Presentation: negative Chiral Spin Representation ne one of coe eq algebra Map of ne one
-- statement:
--   In positive hyperbolic rank, a nontrivial scalar spin element acts nontrivially on the
--   negative-chiral half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L919-L932
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L919-L932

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

theorem Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    P.negativeChiralSpinRepresentation x ≠ 1 := by sorry
