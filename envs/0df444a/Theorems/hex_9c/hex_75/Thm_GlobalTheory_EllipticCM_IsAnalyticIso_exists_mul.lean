-- Prove2me | Theorems.hex_9c.hex_75.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_exists_mul
-- name    : GlobalTheory.EllipticCM.IsAnalyticIso.exists_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:01.147424+00:00
-- url     : https://prove2.me/theorems/9c754afe-e07e-45b7-a954-f067fb1f0dce
-- title:
--   Is Analytic Iso: exists mul
-- statement:
--   The Is Analytic Iso construction uses the exists mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L160-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L160-L193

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

theorem GlobalTheory.EllipticCM.IsAnalyticIso.exists_mul {ξ : (ℂ ⧸ Λ) ≃+ X.toAffine.Point} (hξ : IsAnalyticIso ξ)
    (h : C • X = latticeCurve L) :
    ∃ α : ℂ, α ≠ 0 ∧ (∀ z, z ∈ Λ ↔ α * z ∈ L.lattice) ∧
      ∀ z : ℂ, ξ z = variableChangePoint C h (latticePoint L (α * z)) := by sorry
