-- Prove2me | Theorems.hex_58.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_forall_isFundamentalDomain_of_mulEquiv_b094e21b7fd1
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_forall_isFundamentalDomain_of_mulEquiv_b094e21b7fd1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:15.266432+00:00
-- url     : https://prove2.me/theorems/585a5b4a-2b4e-516e-a09f-f43131674a6a
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding forall is Fundamental Domain of mul Equiv b094e21b7fd1: P2 M Ground Theory Heights  Heights Finite Covolume Her
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding forall is Fundamental Domain of mul Equiv b094e21b7fd1 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding forall is Fundamental Domain of mul Equiv b094e21b7fd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L319-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L319-L346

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
variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G']
  [BorelSpace G']

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_forall_isFundamentalDomain_of_mulEquiv_b094e21b7fd1 (Φ : G ≃* G') (hΦ : Continuous Φ)
    (hΦ' : Continuous Φ.symm) {Γ : Subgroup G} {Γ' : Subgroup G'} (hΓ : Γ.map Φ.toMonoidHom = Γ')
    (U : ℝ → Set G) (U' : ℝ → Set G') (hU : ∀ t, Φ ⁻¹' U' t = U t) (k : ℕ)
    (hB : ∀ μ' : Measure G', μ'.IsHaarMeasure → ∀ s' : Set G', IsFundamentalDomain Γ' s' μ' →
      μ' (s' ∩ U' 1) < ⊤ ∧ ∀ t : ℝ, 0 < t → μ' (s' ∩ U' t) = ENNReal.ofReal t ^ k * μ' (s' ∩ U' 1))
    (μ : Measure G) [μ.IsHaarMeasure] (s : Set G) (hs : IsFundamentalDomain Γ s μ) :
    μ (s ∩ U 1) < ⊤ ∧ ∀ t : ℝ, 0 < t → μ (s ∩ U t) = ENNReal.ofReal t ^ k * μ (s ∩ U 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«Unfolding».«forall_isFundamentalDomain_of_mulEquiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_forall_isFundamentalDomain_of_mulEquiv_b094e21b7fd1
