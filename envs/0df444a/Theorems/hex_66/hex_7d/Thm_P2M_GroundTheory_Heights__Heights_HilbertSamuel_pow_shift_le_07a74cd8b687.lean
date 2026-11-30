-- Prove2me | Theorems.hex_66.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:21.942157+00:00
-- url     : https://prove2.me/theorems/667d4bc9-0d69-50dc-b6ed-9690e0c2c44e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel pow shift le 07a74cd8b687: P2 M Ground Theory Heights  Heights Hilbert Samuel pow shift le 07a74cd8b687
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel pow shift le 07a74cd8b687 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel pow shift le 07a74cd8b687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L131-L138

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687 {a s b : K → ℕ} (h : tdeg b ≤ tdeg a + tdeg s) (m : ℕ) :
    ((tdeg b : ℝ) + 1) ^ m ≤ ((tdeg s : ℝ) + 1) ^ m * ((tdeg a : ℝ) + 1) ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«pow_shift_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687
