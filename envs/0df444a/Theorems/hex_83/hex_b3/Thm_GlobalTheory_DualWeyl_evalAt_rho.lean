-- Prove2me | Theorems.hex_83.hex_b3.Thm_GlobalTheory_DualWeyl_evalAt_rho
-- name    : GlobalTheory.DualWeyl.evalAt_rho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:47:37.105101+00:00
-- url     : https://prove2.me/theorems/83b3e42c-4c80-44fa-bace-2657103fd25e
-- title:
--   Dual Weyl: eval At rho
-- statement:
--   The Dual Weyl construction uses the eval At rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L312-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L312-L313

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
variable {R S : Type} [CommRing R] [CommRing S] {la : Fin N → ℕ}

theorem GlobalTheory.DualWeyl.evalAt_rho (y g : Matrix (Fin N) (Fin N) R) (f : nabla la R) :
    evalAt y (rho la R g f : Pol N R) = evalAt (gᵀ * y) f := by sorry
