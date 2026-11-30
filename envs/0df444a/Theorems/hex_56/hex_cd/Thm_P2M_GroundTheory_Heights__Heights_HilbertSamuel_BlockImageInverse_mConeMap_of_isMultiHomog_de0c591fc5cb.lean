-- Prove2me | Theorems.hex_56.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mConeMap_of_isMultiHomog_de0c591fc5cb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mConeMap_of_isMultiHomog_de0c591fc5cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:49.572463+00:00
-- url     : https://prove2.me/theorems/56cd2c88-35b1-5ee5-9944-717f6e794703
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse m Cone Map of is Multi Homog de0c591fc5cb: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse m Cone Map of i
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse m Cone Map of is Multi Homog de0c591fc5cb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse m Cone Map of is Multi Homog de0c591fc5cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L171-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L171-L178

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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mConeMap_of_isMultiHomog_de0c591fc5cb (y : (Σ k, ι k) → Ω) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    mConeMap y f = (∏ k, (X k : MvPolynomial K Ω) ^ a k) * C (aeval y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«mConeMap_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mConeMap_of_isMultiHomog_de0c591fc5cb
