-- Prove2me | Theorems.hex_84.hex_54.Thm_GlobalTheory_ThetaLine_of_dual_families
-- name    : GlobalTheory.ThetaLine.of_dual_families
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:00:20.257367+00:00
-- url     : https://prove2.me/theorems/84546997-2082-5bf2-914d-f0c579bfc314
-- title:
--   Theta Line: of dual families
-- statement:
--   The Theta Line construction uses the of dual families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaSpaceSelfDualPairAtMostLine.lean#L145-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaSpaceSelfDualPairAtMostLine.lean#L145-L250

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLatticeStatement
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrtStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDualStatement
import Definitions.hex_db.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferentStatement
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyHomLatticeStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_6b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionSelfDualExistsEqSmulStatement
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaLine
variable {D : D7} {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)

theorem GlobalTheory.ThetaLine.of_dual_families (hG : admG1 D) (hC : Crv D cc δ)
    (S : Set (Matrix (Fin N') (Fin N) D.host.E))
    (hS : ∀ x ∈ S, ∀ y ∈ S, hYY D x y ∈ (algebraMap (𝓞 D.host.K) D.host.K).range)
    {r : ℕ} (y y' : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hy : ∀ i, y i ∈ S)
    (hy' : ∀ i, y' i ∈ S) (h : ∀ x, x = ∑ i, hYY D x (y' i) • y i) (A : AddSubgroup (VC D N N'))
    (hA : A = AddSubgroup.closure
      {z | ∃ w ∈ lamOf D cc δ, ∃ x ∈ S, z = w • embV D (tor0 D cc δ) x}) :
    (∀ F ∈ ThSp D (tor0 D cc δ) A, ∀ G ∈ ThSp D (tor0 D cc δ) A, G ≠ 0 → ∃ c : ℂ, F = c • G) ∧ (∀ x ∈ A, ∀ F, Wd D (tor0 D cc δ) x F = fun z => al D (tor0 D cc δ) x * U D (tor0 D cc δ) x F z) ∧ (∀ x ∈ A, ∀ y ∈ A, ∃ m : ℤ, (Hf D (tor0 D cc δ) x y).im = m) ∧ (∀ x, (∀ y ∈ A, ∃ m : ℤ, (Hf D (tor0 D cc δ) x y).im = m) → x ∈ A) ∧ A.FG ∧ Submodule.span ℝ (A : Set (VC D N N')) = ⊤ ∧ ∀ x ∈ A, ∃ m : ℤ, qH D (tor0 D cc δ) x = m := by sorry
