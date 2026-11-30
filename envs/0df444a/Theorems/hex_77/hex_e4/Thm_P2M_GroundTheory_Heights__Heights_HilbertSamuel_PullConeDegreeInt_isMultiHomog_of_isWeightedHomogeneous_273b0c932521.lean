-- Prove2me | Theorems.hex_77.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isMultiHomog_of_isWeightedHomogeneous_273b0c932521
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isMultiHomog_of_isWeightedHomogeneous_273b0c932521
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:43.582985+00:00
-- url     : https://prove2.me/theorems/77e40b16-90fc-50df-95ae-a716433df53b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Multi Homog of is Weighted Homogeneous 273b0c932521: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Multi Homog of is Weighted Homogeneous 273b0c932521 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Multi Homog of is Weighted Homogeneous 273b0c932521 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L25-L28

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
import Theorems.hex_68.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isMultiHomog_of_isWeightedHomogeneous_021697ac01dc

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isMultiHomog_of_isWeightedHomogeneous_273b0c932521 {f : MRing ι} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) : IsMultiHomog f a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegreeInt».«isMultiHomog_of_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isMultiHomog_of_isWeightedHomogeneous_273b0c932521
