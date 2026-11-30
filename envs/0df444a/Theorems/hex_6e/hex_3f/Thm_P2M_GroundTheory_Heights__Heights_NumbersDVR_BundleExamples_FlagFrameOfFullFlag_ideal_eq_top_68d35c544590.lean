-- Prove2me | Theorems.hex_6e.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:55.65721+00:00
-- url     : https://prove2.me/theorems/6e3fcce8-2b6a-522f-856c-65f33cec726f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag ideal eq top 68d35c544590: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Fl
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag ideal eq top 68d35c544590 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag ideal eq top 68d35c544590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L37-L48

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590 {R : Type*} [CommRing R] {k : ℕ} (f c : Fin k → R)
    (hsum : ∑ l, c l * f l = 1) (J : Ideal R) (hJ : ∀ l, ∃ n : ℕ, f l ^ n ∈ J) : J = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«FlagFrameOfFullFlag».«ideal_eq_top» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590
