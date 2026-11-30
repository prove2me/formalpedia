-- Prove2me | Theorems.hex_74.hex_ce.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinIsometryImageSubmoduleAction_mul
-- name    : Spinor.HyperbolicPresentation.negativeChiralSpinIsometryImageSubmoduleAction_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:31.068179+00:00
-- url     : https://prove2.me/theorems/74ce1a3a-9a28-5214-9424-2441aefd775f
-- title:
--   Hyperbolic Presentation: negative Chiral Spin Isometry Image Submodule Action mul
-- statement:
--   The Hyperbolic Presentation construction uses the negative Chiral Spin Isometry Image Submodule Action mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1264-L1288
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1264-L1288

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

theorem Spinor.HyperbolicPresentation.negativeChiralSpinIsometryImageSubmoduleAction_mul
    (P : HyperbolicPresentation Q)
    (g h : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.negativeChiralSpinorModule) :
    P.negativeChiralSpinIsometryImageSubmoduleAction (g * h) L =
      P.negativeChiralSpinIsometryImageSubmoduleAction g
        (P.negativeChiralSpinIsometryImageSubmoduleAction h L) := by sorry
