-- Prove2me | Theorems.hex_d3.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isBasePtFree_blockForms_89b6567bbca6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isBasePtFree_blockForms_89b6567bbca6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:31.640025+00:00
-- url     : https://prove2.me/theorems/d35f66ff-7a87-5806-a434-bc07e0f4a289
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Base Pt Free block Forms 89b6567bbca6: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Base Pt Free block Fo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Base Pt Free block Forms 89b6567bbca6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Base Pt Free block Forms 89b6567bbca6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L47-L60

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isBasePtFree_blockForms_89b6567bbca6 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix κ) (ι k₀) ℤ}
    {N : Matrix (ι k₀) (Ix κ) ℤ} {x : Ix κ → Ω} (h : IsBlockImage y k₀ M N x) :
    IsBasePtFree (mCoordIdeal y) (blockForms k₀ M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageTop».«isBasePtFree_blockForms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isBasePtFree_blockForms_89b6567bbca6
