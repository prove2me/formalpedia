-- Prove2me | Theorems.hex_a9.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_log_h_eventuallyEq_22fa329476de
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_log_h_eventuallyEq_22fa329476de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:41.484357+00:00
-- url     : https://prove2.me/theorems/a9e947dc-5f2b-53b9-aad7-4f31fb0f8a80
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps log h eventually Eq 22fa329476de: P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps log h eventually Eq 22fa329476de
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps log h eventually Eq 22fa329476de construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps log h eventually Eq 22fa329476de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSHProps.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSHProps.lean#L23-L31

import Mathlib
import Definitions.hex_8a.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_6d.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSHProps
import Theorems.hex_db.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_isOpen_noZeroBlock_d982401b3f8e
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_63.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_levi_Phi_d5cfcffc1145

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (sqSum)
open GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi (levi_Phi leviForm_phi_nonneg isOpen_noZeroBlock blk)
open GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSHProps
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_log_h_eventuallyEq_22fa329476de {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    (fun y => Real.log ((scaledFSH ι).h y)) =ᶠ[𝓝 z]
      fun y => (∑ k, Real.log ((fsMetric (ι k)).ρ (fun i => y ⟨k, i⟩))) + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ScaledFSHProps».«log_h_eventuallyEq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_log_h_eventuallyEq_22fa329476de
