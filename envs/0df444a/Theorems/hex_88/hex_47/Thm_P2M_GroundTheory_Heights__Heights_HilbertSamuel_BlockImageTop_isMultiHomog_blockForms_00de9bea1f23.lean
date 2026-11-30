-- Prove2me | Theorems.hex_88.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isMultiHomog_blockForms_00de9bea1f23
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isMultiHomog_blockForms_00de9bea1f23
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:33.158896+00:00
-- url     : https://prove2.me/theorems/8847cc05-8fd0-5741-a302-0544ed661951
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Multi Homog block Forms 00de9bea1f23: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Multi Homog block Form
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Multi Homog block Forms 00de9bea1f23 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Multi Homog block Forms 00de9bea1f23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L19-L30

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isMultiHomog_blockForms_00de9bea1f23 (k₀ : K) (M : Matrix (Ix κ) (ι k₀) ℤ) (q : Σ k, GlobalTheory κ k) :
    IsMultiHomog (blockForms k₀ M q) (blockDeg k₀ 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageTop».«isMultiHomog_blockForms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isMultiHomog_blockForms_00de9bea1f23
