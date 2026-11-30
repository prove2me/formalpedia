-- Prove2me | Theorems.hex_5b.hex_69.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_form_of_matrix_dbde188c92dc
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_form_of_matrix_dbde188c92dc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:02.479916+00:00
-- url     : https://prove2.me/theorems/5b69be6d-5a20-5a47-9223-896c546fb8b8
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding unfolding form of matrix dbde188c92dc: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comp
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding unfolding form of matrix dbde188c92dc construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding unfolding form of matrix dbde188c92dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L276-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L276-L309

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_form_of_matrix_dbde188c92dc
    (hB : ∀ (M : IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v)) (D : ℕ)
      (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E),
      IndefiniteRowSideFullHecke.FiniteCovolume.IsDIntegral (divisionPairOfAdelicFormsFaceColumnsData h v) D L → v₀ ∈ L → v₀ ≠ 0 →
      (divisionPairOfAdelicFormsFaceColumnsData h v).h v₀ v₀ = 0 →
      ∀ μ : Measure (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)), μ.IsHaarMeasure →
      ∀ s : Set (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)),
        IsFundamentalDomain (IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L v₀) s μ →
        (∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ 1 g ∂μ) < ⊤ ∧
        ∀ t : ℝ, 0 < t → (∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ t g ∂μ) =
          ENNReal.ofReal t ^ (2 * IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E * (N - 1)) *
            ∫⁻ g in s, IndefiniteRowSideFullHecke.FiniteCovolume.belowInd M v₀ 1 g ∂μ) :
    UnfoldingIntegral.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«Unfolding».«unfolding_form_of_matrix» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_form_of_matrix_dbde188c92dc
