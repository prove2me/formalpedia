-- Prove2me | Theorems.hex_d9.hex_70.Thm_GroundTheory_Automorphic_RightCosetSpace_inner_integrated_toLp
-- name    : GroundTheory.Automorphic.RightCosetSpace.inner_integrated_toLp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:49.331957+00:00
-- url     : https://prove2.me/theorems/d970b348-0c83-52b5-8c3b-8c42122abbec
-- title:
--   Right Coset Space: inner integrated to Lp
-- statement:
--   The Right Coset Space construction uses the inner integrated to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L153-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L153-L200

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.inner_integrated_toLp (f : CompactlySupportedContinuousMap G ℂ)
    (φ ψ : C(RightCosetSpace Γ, ℂ)) :
    ⟪ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ ψ,
      (rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)
        (ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ φ)⟫_ℂ =
      ∫ x, conj (ψ x) * ∫ y, quotientKernel Γ f (x, y) * φ y ∂quotientMeasure Γ μ
        ∂quotientMeasure Γ μ := by sorry
