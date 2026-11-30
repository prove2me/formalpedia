-- Prove2me | Theorems.hex_c8.hex_53.Thm_GroundTheory_Automorphic_RightCosetSpace_isHilbertSchmidt_kernelOperator
-- name    : GroundTheory.Automorphic.RightCosetSpace.isHilbertSchmidt_kernelOperator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:15.1892+00:00
-- url     : https://prove2.me/theorems/c853aa94-dae1-5708-9632-8ea309e3cdb4
-- title:
--   Right Coset Space: is Hilbert Schmidt kernel Operator
-- statement:
--   The Right Coset Space construction uses the is Hilbert Schmidt kernel Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientKernel.lean#L149-L151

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
omit [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.isHilbertSchmidt_kernelOperator (f : CompactlySupportedContinuousMap G ℂ) :
    IsHilbertSchmidt (kernelOperator Γ μ f) := by sorry
