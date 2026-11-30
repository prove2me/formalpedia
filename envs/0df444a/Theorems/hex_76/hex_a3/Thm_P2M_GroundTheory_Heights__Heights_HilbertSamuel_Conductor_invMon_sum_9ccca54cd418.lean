-- Prove2me | Theorems.hex_76.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_sum_9ccca54cd418
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_sum_9ccca54cd418
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:26.944339+00:00
-- url     : https://prove2.me/theorems/76a300f9-7c25-5801-b1be-2784b58bfca1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon sum 9ccca54cd418: P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon sum 9ccca54cd418
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon sum 9ccca54cd418 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor inv Mon sum 9ccca54cd418 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L28-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_sum_9ccca54cd418 {β : Type} (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (s : Finset β) (δ : β → K → ℕ) :
    ∏ b ∈ s, invMon y c (δ b) = invMon y c (∑ b ∈ s, δ b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Conductor».«invMon_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_invMon_sum_9ccca54cd418
