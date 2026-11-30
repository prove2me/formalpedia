-- Prove2me | Theorems.hex_69.hex_22.Thm_GroundTheory_Automorphic_RightCosetSpace_tendsto_rightRegular_of_continuous
-- name    : GroundTheory.Automorphic.RightCosetSpace.tendsto_rightRegular_of_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:35.887138+00:00
-- url     : https://prove2.me/theorems/6922c915-9eea-5cdb-95e9-7ca0636a31e7
-- title:
--   Right Coset Space: tendsto right Regular of continuous
-- statement:
--   The Right Coset Space construction uses the tendsto right Regular of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientRightRegular.lean#L138-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientRightRegular.lean#L138-L157

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant]
variable [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.RightCosetSpace.tendsto_rightRegular_of_continuous {ψ : RightCosetSpace Γ → ℂ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (g₀ : G) :
    Tendsto (fun g ↦ rightRegular Γ μ g ((hc.memLp_of_hasCompactSupport hs).toLp ψ)) (𝓝 g₀)
      (𝓝 (rightRegular Γ μ g₀ ((hc.memLp_of_hasCompactSupport hs).toLp ψ))) := by sorry
