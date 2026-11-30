-- Prove2me | Theorems.hex_db.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_levi_phi_pos_of_ne_2931bf089ab0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_levi_phi_pos_of_ne_2931bf089ab0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:51.504054+00:00
-- url     : https://prove2.me/theorems/db148190-7733-43c4-af86-3de98612231b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi levi phi pos of ne 2931bf089ab0: P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi levi phi pos of ne 2931bf089ab0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi levi phi pos of ne 2931bf089ab0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi levi phi pos of ne 2931bf089ab0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L48-L72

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_levi_phi_pos_of_ne_2931bf089ab0 {z w : J → ℂ} (hz : ∃ i, z i ≠ 0)
    (hw : ∀ c : ℂ, w ≠ fun p => c * z p) : 0 < leviForm phi z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FubiniLevi».«levi_phi_pos_of_ne» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_levi_phi_pos_of_ne_2931bf089ab0
