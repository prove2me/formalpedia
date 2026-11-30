-- Prove2me | Theorems.hex_c7.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isMultiHomog_iff_wB_84da7900bfb0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isMultiHomog_iff_wB_84da7900bfb0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:29.398679+00:00
-- url     : https://prove2.me/theorems/c7ee98ec-fa40-5cee-9f50-69d46ee30e81
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Multi Homog iff w B 84da7900bfb0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Multi Homog iff w B 84da79
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Multi Homog iff w B 84da7900bfb0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Multi Homog iff w B 84da7900bfb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L87-L97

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isMultiHomog_iff_wB_84da7900bfb0 (f : MRing ι) (a : K → ℕ) :
    IsMultiHomog f a ↔ IsWeightedHomogeneous wB f a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«isMultiHomog_iff_wB» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isMultiHomog_iff_wB_84da7900bfb0
