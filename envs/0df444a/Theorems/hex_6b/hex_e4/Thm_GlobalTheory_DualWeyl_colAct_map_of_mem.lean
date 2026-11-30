-- Prove2me | Theorems.hex_6b.hex_e4.Thm_GlobalTheory_DualWeyl_colAct_map_of_mem
-- name    : GlobalTheory.DualWeyl.colAct_map_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:55:37.020546+00:00
-- url     : https://prove2.me/theorems/6be49fea-a220-5deb-92ab-d487f25d9081
-- title:
--   Dual Weyl: col Act map of mem
-- statement:
--   The Dual Weyl construction uses the col Act map of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L130-L133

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
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.DualWeyl.colAct_map_of_mem [IsDomain S] (φ : R →+* S) {la : Fin N → ℕ} {f : Pol N R} (hf : f ∈ nabla la R)
    (b : Matrix (Fin N) (Fin N) S) (hb : b.BlockTriangular id) :
    colAct b (map φ f) = diagChar la b • map φ f := by sorry
