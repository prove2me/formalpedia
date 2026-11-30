-- Prove2me | Theorems.hex_68.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isMultiHomog_of_isWeightedHomogeneous_021697ac01dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isMultiHomog_of_isWeightedHomogeneous_021697ac01dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:21.688106+00:00
-- url     : https://prove2.me/theorems/68fc71fc-887d-5df4-bfd9-74cf9fd5fa6c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree is Multi Homog of is Weighted Homogeneous 021697ac01dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree is Multi Homog of is Weighted Homogeneous 021697ac01dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree is Multi Homog of is Weighted Homogeneous 021697ac01dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L30-L33

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegree
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isMultiHomog_of_isWeightedHomogeneous_021697ac01dc {f : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) : IsMultiHomog f a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegree».«isMultiHomog_of_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isMultiHomog_of_isWeightedHomogeneous_021697ac01dc
