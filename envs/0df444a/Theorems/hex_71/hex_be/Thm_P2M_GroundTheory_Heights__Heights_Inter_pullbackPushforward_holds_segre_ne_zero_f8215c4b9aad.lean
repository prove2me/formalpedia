-- Prove2me | Theorems.hex_71.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_ne_zero_f8215c4b9aad
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_ne_zero_f8215c4b9aad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:37:58.095588+00:00
-- url     : https://prove2.me/theorems/71beb163-1b51-4ef1-a981-81401c376103
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds segre ne zero f8215c4b9aad: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds segre ne zero f8215c4b9aad
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds segre ne zero f8215c4b9aad construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds segre ne zero f8215c4b9aad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L77-L82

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_ne_zero_f8215c4b9aad {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : segre z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«segre_ne_zero» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_ne_zero_f8215c4b9aad
