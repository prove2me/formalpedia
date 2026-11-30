-- Prove2me | Theorems.hex_d8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_blockSubst_f13fcb8653f9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_blockSubst_f13fcb8653f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:28.150133+00:00
-- url     : https://prove2.me/theorems/d8703fc4-4b35-570f-82aa-646c10023655
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous block Subst f13fcb8653f9: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous block Subs
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous block Subst f13fcb8653f9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous block Subst f13fcb8653f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L29-L34

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_blockSubst_f13fcb8653f9 (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) (p : Σ k, ι k) :
    (blockSubst k₀ N p).IsHomogeneous 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«isHomogeneous_blockSubst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_blockSubst_f13fcb8653f9
