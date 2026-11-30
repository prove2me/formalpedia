-- Prove2me | Theorems.hex_50.hex_0e.Thm_GlobalTheory_AutomorphicL2KernelContinuous_finite_contributing
-- name    : GlobalTheory.AutomorphicL2KernelContinuous.finite_contributing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:27:18.926298+00:00
-- url     : https://prove2.me/theorems/500e7e88-ac57-586b-94d7-83e9acd3560e
-- title:
--   Automorphic L2 Kernel Continuous: finite contributing
-- statement:
--   The Automorphic L2 Kernel Continuous construction uses the finite contributing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L11-L16

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology
open GlobalTheory GlobalTheory.AutomorphicL2KernelContinuous
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G} [DiscreteTopology Γ] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2KernelContinuous.finite_contributing (hc : HasCompactSupport f) {C C' : Set G} (hC : IsCompact C) (hC' : IsCompact C') :
    {γ : Γ | ∃ x ∈ C, ∃ y ∈ C', f (x⁻¹ * γ * y) ≠ 0}.Finite := by sorry
