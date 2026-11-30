-- Prove2me | Theorems.hex_a3.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_isFractionRing_chartRingZ_52002eb9dcd1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_isFractionRing_chartRingZ_52002eb9dcd1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:01.285054+00:00
-- url     : https://prove2.me/theorems/a3e26919-e36a-591d-b799-2e2dffb83259
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor is Fraction Ring chart Ring Z 52002eb9dcd1: P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor is Fraction Ring chart Ring Z 5200
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor is Fraction Ring chart Ring Z 52002eb9dcd1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor is Fraction Ring chart Ring Z 52002eb9dcd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L45-L52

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_isFractionRing_chartRingZ_52002eb9dcd1 (y : (Σ k, ι k) → Ω) (hbir : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : IsFractionRing (chartRingZ y c) Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Conductor».«isFractionRing_chartRingZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_isFractionRing_chartRingZ_52002eb9dcd1
