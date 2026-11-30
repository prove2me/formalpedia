-- Prove2me | Theorems.hex_bc.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_add_52118bada946
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_add_52118bada946
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:49.905875+00:00
-- url     : https://prove2.me/theorems/bc23d7da-5e28-436d-bb7d-c1484e1bf412
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog add 52118bada946: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog add 52118b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog add 52118bada946 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog add 52118bada946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L23-L29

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_add_52118bada946 {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«isMultiHomog_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_add_52118bada946
