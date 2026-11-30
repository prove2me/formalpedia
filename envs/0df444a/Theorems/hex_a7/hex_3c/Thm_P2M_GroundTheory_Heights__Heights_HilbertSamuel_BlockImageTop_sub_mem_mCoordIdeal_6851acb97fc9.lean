-- Prove2me | Theorems.hex_a7.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_sub_mem_mCoordIdeal_6851acb97fc9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_sub_mem_mCoordIdeal_6851acb97fc9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:15:02.048328+00:00
-- url     : https://prove2.me/theorems/a73c5424-f40e-5634-8bde-4b436f32e193
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top sub mem m Coord Ideal 6851acb97fc9: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top sub mem m Coord Ideal 6851acb9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top sub mem m Coord Ideal 6851acb97fc9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top sub mem m Coord Ideal 6851acb97fc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L32-L45

import Mathlib
import Definitions.hex_6b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageTop
import Definitions.hex_00.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphChangeOfModel
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageTop
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_sub_mem_mCoordIdeal_6851acb97fc9 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix κ) (ι k₀) ℤ}
    {N : Matrix (ι k₀) (Ix κ) ℤ} {x : Ix κ → Ω} (h : IsBlockImage y k₀ M N x) (i : ι k₀) :
    X ⟨k₀, i⟩ - ∑ j, C (N i j) * blockForms k₀ M j ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageTop».«sub_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_sub_mem_mCoordIdeal_6851acb97fc9
