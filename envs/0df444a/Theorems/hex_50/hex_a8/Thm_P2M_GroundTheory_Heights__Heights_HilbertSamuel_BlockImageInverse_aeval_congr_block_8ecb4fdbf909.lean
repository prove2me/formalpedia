-- Prove2me | Theorems.hex_50.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_congr_block_8ecb4fdbf909
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_congr_block_8ecb4fdbf909
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:20:37.655125+00:00
-- url     : https://prove2.me/theorems/50a83936-ce0a-54d9-8fe0-a44bd12485f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval congr block 8ecb4fdbf909: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval congr block 8ecb4fdb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval congr block 8ecb4fdbf909 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval congr block 8ecb4fdbf909 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L150-L163

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_congr_block_8ecb4fdbf909 [DecidableEq K] {S : Type*} [CommRing S] [Algebra ℤ S] {h : MRing ι} {k₀ : K} {n : ℕ}
    (hh : IsMultiHomog h (blockDeg k₀ n)) {v w : (Σ k, ι k) → S} (hvw : ∀ i, v ⟨k₀, i⟩ = w ⟨k₀, i⟩) :
    aeval v h = aeval w h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«aeval_congr_block» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_congr_block_8ecb4fdbf909
