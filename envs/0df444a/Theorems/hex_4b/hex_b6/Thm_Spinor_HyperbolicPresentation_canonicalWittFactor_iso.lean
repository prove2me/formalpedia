-- Prove2me | Theorems.hex_4b.hex_b6.Thm_Spinor_HyperbolicPresentation_canonicalWittFactor_iso
-- name    : Spinor.HyperbolicPresentation.canonicalWittFactor_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:40.544055+00:00
-- url     : https://prove2.me/theorems/4bb6e68c-f2d4-5b6b-9518-bc574d37a273
-- title:
--   Hyperbolic Presentation: canonical Witt Factor iso
-- statement:
--   The Hyperbolic Presentation construction uses the canonical Witt Factor iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1395-L1402
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1395-L1402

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

theorem Spinor.HyperbolicPresentation.canonicalWittFactor_iso (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonicalWittFactor (K := K) Q hQ).iso =
      let eW := QuadraticForm.orthogonalAmbientWittSubspaceEquivOfIsCompl
        (K := K) Q Q.wittSubspace Q.wittSubspaceComplement
      (QuadraticForm.orthogonalAmbientWittResidualSplitIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := Q.wittSubspace) (U := Q.wittSubspaceComplement)
        hQ Q.wittSubspace_isTotallyIsotropic Q.wittSubspaceComplement_isCompl).trans
        (QuadraticForm.dualProdIsometry (R := K) eW.symm) := by sorry
