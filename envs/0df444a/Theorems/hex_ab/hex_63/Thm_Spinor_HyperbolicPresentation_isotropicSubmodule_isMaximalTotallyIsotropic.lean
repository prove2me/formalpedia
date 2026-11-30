-- Prove2me | Theorems.hex_ab.hex_63.Thm_Spinor_HyperbolicPresentation_isotropicSubmodule_isMaximalTotallyIsotropic
-- name    : Spinor.HyperbolicPresentation.isotropicSubmodule_isMaximalTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:06.111289+00:00
-- url     : https://prove2.me/theorems/ab63fc53-f2ca-5cba-b1e2-f69097e45c20
-- title:
--   Hyperbolic Presentation: isotropic Submodule is Maximal Totally Isotropic
-- statement:
--   The transported isotropic subspace is maximal totally isotropic.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L193-L196
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L193-L196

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

theorem Spinor.HyperbolicPresentation.isotropicSubmodule_isMaximalTotallyIsotropic [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) : Q.IsMaximalTotallyIsotropic (P.isotropicSubmodule) := by sorry
