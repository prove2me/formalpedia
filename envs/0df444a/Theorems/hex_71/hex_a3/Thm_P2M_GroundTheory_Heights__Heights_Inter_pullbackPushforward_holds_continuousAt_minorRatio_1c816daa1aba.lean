-- Prove2me | Theorems.hex_71.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_minorRatio_1c816daa1aba
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_minorRatio_1c816daa1aba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:55.304136+00:00
-- url     : https://prove2.me/theorems/71a35a73-ff66-4f79-b765-686e38c8a61b
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At minor Ratio 1c816daa1aba: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At minor Ra
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At minor Ratio 1c816daa1aba construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At minor Ratio 1c816daa1aba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L43-L48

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

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_minorRatio_1c816daa1aba (b : Ω → ℂ) {a : Ω → ℂ} (ha : a ≠ 0) :
    ContinuousAt (minorRatio b) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«continuousAt_minorRatio» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_minorRatio_1c816daa1aba
