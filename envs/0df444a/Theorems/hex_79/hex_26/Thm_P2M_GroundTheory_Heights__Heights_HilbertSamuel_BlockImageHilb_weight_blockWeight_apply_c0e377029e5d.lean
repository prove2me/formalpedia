-- Prove2me | Theorems.hex_79.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_weight_blockWeight_apply_c0e377029e5d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_weight_blockWeight_apply_c0e377029e5d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:52.395736+00:00
-- url     : https://prove2.me/theorems/7926d56b-e798-5db2-876d-f8ac51f1af5d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb weight block Weight apply c0e377029e5d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb weight block Weight appl
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb weight block Weight apply c0e377029e5d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb weight block Weight apply c0e377029e5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L70-L73

import Mathlib
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageHilb
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_weight_blockWeight_apply_c0e377029e5d (μ : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (NumbersDVR.blockWeight ι) μ k = ∑ i : ι k, μ ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageHilb».«weight_blockWeight_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_weight_blockWeight_apply_c0e377029e5d
