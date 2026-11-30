-- Prove2me | Theorems.hex_b0.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_ne_zero_9eae24067974
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_ne_zero_9eae24067974
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:51:32.64402+00:00
-- url     : https://prove2.me/theorems/b0aa0ae3-2adc-5f50-937f-1bc828b56a0b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi sq Sum ne zero 9eae24067974: P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi sq Sum ne zero 9eae24067974
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi sq Sum ne zero 9eae24067974 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi sq Sum ne zero 9eae24067974 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L43-L46

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLevi
import Definitions.hex_dc.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLeviGen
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open ReciprocityTheory.ChartRestriction.G.Geo
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_ne_zero_9eae24067974 {z : J → ℂ} (hz : ∃ i, z i ≠ 0) : sqSum z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FubiniLevi».«sqSum_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_ne_zero_9eae24067974
