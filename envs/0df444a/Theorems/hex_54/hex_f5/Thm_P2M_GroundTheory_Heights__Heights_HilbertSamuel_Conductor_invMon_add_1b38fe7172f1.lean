-- Prove2me | Theorems.hex_54.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_add_1b38fe7172f1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_add_1b38fe7172f1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:47.383527+00:00
-- url     : https://prove2.me/theorems/54f5ee3c-fcf9-5bb4-8c85-c36ef386e88f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon add 1b38fe7172f1: P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon add 1b38fe7172f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon add 1b38fe7172f1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon add 1b38fe7172f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L23-L26

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PFiniteIntegralClosure
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_add_1b38fe7172f1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (δ ε : K → ℕ) :
    invMon y c (δ + ε) = invMon y c δ * invMon y c ε := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Conductor».«invMon_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_add_1b38fe7172f1
