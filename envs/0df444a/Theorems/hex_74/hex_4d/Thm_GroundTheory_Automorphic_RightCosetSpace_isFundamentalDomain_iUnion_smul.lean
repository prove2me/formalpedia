-- Prove2me | Theorems.hex_74.hex_4d.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_iUnion_smul
-- name    : GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_iUnion_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:43.964127+00:00
-- url     : https://prove2.me/theorems/744dd94b-4412-5b94-997f-50da40b26965
-- title:
--   Right Coset Space: is Fundamental Domain i Union smul
-- statement:
--   The Right Coset Space construction uses the is Fundamental Domain i Union smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L183-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L183-L234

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
omit [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] [CompactSpace (RightCosetSpace Γ)]
  [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_iUnion_smul (γ : Γ) {δ : {γ' : Γ // IsConj γ γ'} → Γ}
    (hδ : ∀ i, (δ i)⁻¹ * γ * δ i = i.1) :
    IsFundamentalDomain (centralizerIn Γ γ)
      (⋃ i, ((δ i : Γ) : G) • fundamentalDomain Γ) μ := by sorry
