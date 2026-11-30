-- Prove2me | Theorems.hex_a3.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_self_bcfc1b6b3ac8
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_self_bcfc1b6b3ac8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:35.897183+00:00
-- url     : https://prove2.me/theorems/a3af7751-e4ed-414d-9c13-3f2c638910df
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio self bcfc1b6b3ac8: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio self bcfc1b6b3ac8
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio self bcfc1b6b3ac8 construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio self bcfc1b6b3ac8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L35-L41

import Mathlib
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_ef.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ContinuousMinorRatioLift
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {Ω : Type} [Fintype Ω]

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_self_bcfc1b6b3ac8 (b : Ω → ℂ) : minorRatio b b = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«minorRatio_self» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_self_bcfc1b6b3ac8
