-- Prove2me | Theorems.hex_c1.hex_15.Thm_Spinor_HyperbolicPresentation_wittFactorOfIsCompl_iso
-- name    : Spinor.HyperbolicPresentation.wittFactorOfIsCompl_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:35.730201+00:00
-- url     : https://prove2.me/theorems/c115b46f-c1a1-5def-98c4-e9b2ff952a9a
-- title:
--   Hyperbolic Presentation: witt Factor Of Is Compl iso
-- statement:
--   The Hyperbolic Presentation construction uses the witt Factor Of Is Compl iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1372-L1378
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1372-L1378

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
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}

theorem Spinor.HyperbolicPresentation.wittFactorOfIsCompl_iso
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (wittFactorOfIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).iso =
      let eW := QuadraticForm.orthogonalAmbientWittSubspaceEquivOfIsCompl (K := K) Q W U
      (QuadraticForm.orthogonalAmbientWittResidualSplitIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).trans
        (QuadraticForm.dualProdIsometry (R := K) eW.symm) := by sorry
