-- Prove2me | Theorems.hex_a6.hex_37.Thm_GlobalTheory_EllipticCM_mapPoint_variableChangePoint
-- name    : GlobalTheory.EllipticCM.mapPoint_variableChangePoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:03:46.422223+00:00
-- url     : https://prove2.me/theorems/a6375f11-724f-5af8-9419-409bccb3a555
-- title:
--   Elliptic CM: map Point variable Change Point
-- statement:
--   The Elliptic CM construction uses the map Point variable Change Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L245-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L245-L256

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {X : WeierstrassCurve ℂ} {Λ : AddSubgroup ℂ} {L : PeriodPair} {C : VariableChange ℂ}

theorem GlobalTheory.EllipticCM.mapPoint_variableChangePoint {Y Y' : WeierstrassCurve ℂ} (σ : ℂ →+* ℂ) (h : C • X = Y)
    (h' : C.map σ • X.map σ = Y') {s : Y.toAffine.Point ≃+ Y'.toAffine.Point}
    (hs : ∀ x y h, ∃ h', s (.some x y h) = .some (σ x) (σ y) h') (P : Y.toAffine.Point) :
    mapPoint X σ (variableChangePoint C h P) = variableChangePoint (C.map σ) h' (s P) := by sorry
