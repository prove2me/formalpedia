-- Prove2me | Theorems.hex_a8.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_sub_mem_mCoordIdeal_56946f78b621
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_sub_mem_mCoordIdeal_56946f78b621
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:33.212078+00:00
-- url     : https://prove2.me/theorems/a8011e8b-4f70-5609-a5f1-892676513bb9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio sub mem m Coord Ideal 56946f78b621: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio sub mem m Coor
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio sub mem m Coord Ideal 56946f78b621 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio sub mem m Coord Ideal 56946f78b621 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L93-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L93-L106

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_sub_mem_mCoordIdeal_56946f78b621 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix κ) (ι k₀) ℤ}
    {N : Matrix (ι k₀) (Ix κ) ℤ} {x : Ix κ → Ω} (h : IsBlockImage y k₀ M N x) (i : ι k₀) :
    X ⟨k₀, i⟩ - ∑ j, C (N i j) * blockForms k₀ M j ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«sub_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_sub_mem_mCoordIdeal_56946f78b621
