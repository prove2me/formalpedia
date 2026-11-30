-- Prove2me | Theorems.hex_9a.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:32.109495+00:00
-- url     : https://prove2.me/theorems/9a6871ea-d4f8-5b74-9b32-21a1b6e4a5bf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog pow 86c21a7d20a0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog pow 86c21a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog pow 86c21a7d20a0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog pow 86c21a7d20a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L73-L76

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0 {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«isMultiHomog_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0
