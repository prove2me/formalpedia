-- Prove2me | Theorems.hex_50.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_fsHerm_h_eq_ddd39187d631
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_fsHerm_h_eq_ddd39187d631
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:21:14.997128+00:00
-- url     : https://prove2.me/theorems/508a625f-16c8-560d-9c41-587ab10e6ab7
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow fs Herm h eq ddd39187d631: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow fs Herm h eq ddd39187d631
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow fs Herm h eq ddd39187d631 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow fs Herm h eq ddd39187d631 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L16-L22

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_fsHerm_h_eq_ddd39187d631 (a : K → ℤ) (z : (Σ k, ι k) → ℂ) :
    (fsHerm ι a).h z = (HermLine.ofMetrics (fun k => fsMetric (ι k)) a).h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«fsHerm_h_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_fsHerm_h_eq_ddd39187d631
