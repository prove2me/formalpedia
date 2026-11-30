-- Prove2me | Theorems.hex_84.hex_45.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6
-- name    : P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:03.028264+00:00
-- url     : https://prove2.me/theorems/8445593f-4251-5e00-9709-73351c828baa
-- title:
--   P2 M Ground Theory Heights  Heights Slice Ideal is Homogeneous lin Form 2cd30fa0c1a6: P2 M Ground Theory Heights  Heights Slice Ideal is Homogeneous lin Form 2cd30fa0c1a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Ideal is Homogeneous lin Form 2cd30fa0c1a6 construction uses the P2 M Ground Theory Heights  Heights Slice Ideal is Homogeneous lin Form 2cd30fa0c1a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceIdeal.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceIdeal.lean#L13-L14

import Mathlib
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6 {n : ℕ} (u : Fin n → ℂ) : (linForm u).IsHomogeneous 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceIdeal».«isHomogeneous_linForm» := P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6
