-- Prove2me | Theorems.hex_82.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:51.557517+00:00
-- url     : https://prove2.me/theorems/820a6188-5baf-412a-8828-dcd20e767dd6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mem radical iff off Blocks db71da8cc6f6: P2 M Ground Theory Heights  Heights Hilbert Samuel mem radical iff off Blocks db71da8cc6f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mem radical iff off Blocks db71da8cc6f6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mem radical iff off Blocks db71da8cc6f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L38-L49

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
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
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6 (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {m : K → ℕ} (hm : ∀ k, 1 ≤ m k)
    {f : MvPolynomial (Σ k, ι k) ℂ} (hf : IsWeightedHomogeneous (blockWeight ι) f m) :
    f ∈ I.radical ↔ f ∈ vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mem_radical_iff_offBlocks» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6
