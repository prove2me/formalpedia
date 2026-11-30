-- Prove2me | Theorems.hex_bc.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_smul_fdf9a44c2dc9
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_smul_fdf9a44c2dc9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:38:30.118623+00:00
-- url     : https://prove2.me/theorems/bc71d5b5-a6c5-418a-b6d2-db15ee777506
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio smul fdf9a44c2dc9: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio smul fdf9a44c2dc9
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio smul fdf9a44c2dc9 construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds minor Ratio smul fdf9a44c2dc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L25-L33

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

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_smul_fdf9a44c2dc9 (b a : Ω → ℂ) {μ : ℂ} (hμ : μ ≠ 0) : minorRatio b (μ • a) = minorRatio b a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«minorRatio_smul» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_smul_fdf9a44c2dc9
