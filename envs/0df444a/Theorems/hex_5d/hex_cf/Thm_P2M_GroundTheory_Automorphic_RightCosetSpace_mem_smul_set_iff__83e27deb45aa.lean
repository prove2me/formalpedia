-- Prove2me | Theorems.hex_5d.hex_cf.Thm_P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
-- name    : P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:55:26.290774+00:00
-- url     : https://prove2.me/theorems/5dcf1f4b-9b08-5d2b-a907-e464826b9f0d
-- title:
--   P2 M Ground Theory Automorphic Right Coset Space mem smul set iff  83e27deb45aa: P2 M Ground Theory Automorphic Right Coset Space mem smul set iff  83e27deb45aa
-- statement:
--   The P2 M Ground Theory Automorphic Right Coset Space mem smul set iff  83e27deb45aa construction uses the P2 M Ground Theory Automorphic Right Coset Space mem smul set iff  83e27deb45aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L171-L172

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]

theorem P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa (a y : G) (s : Set G) : y ∈ a • s ↔ a⁻¹ * y ∈ s := by sorry

alias «GroundTheory».«Automorphic».«RightCosetSpace».«mem_smul_set_iff'» := P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
