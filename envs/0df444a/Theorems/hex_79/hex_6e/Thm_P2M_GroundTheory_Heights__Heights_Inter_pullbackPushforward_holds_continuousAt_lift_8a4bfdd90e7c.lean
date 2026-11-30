-- Prove2me | Theorems.hex_79.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_lift_8a4bfdd90e7c
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_lift_8a4bfdd90e7c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:41:15.150198+00:00
-- url     : https://prove2.me/theorems/796e0f4a-f7ab-4571-9310-56cb57003748
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At lift 8a4bfdd90e7c: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At lift 8a4bfdd90e
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At lift 8a4bfdd90e7c construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous At lift 8a4bfdd90e7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L87-L96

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
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_lift_8a4bfdd90e7c (x : R.X) : ContinuousAt (fun x' => R.lift x x') x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«continuousAt_lift» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_lift_8a4bfdd90e7c
