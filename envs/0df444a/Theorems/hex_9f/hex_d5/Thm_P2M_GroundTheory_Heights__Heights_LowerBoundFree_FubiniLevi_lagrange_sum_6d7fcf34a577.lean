-- Prove2me | Theorems.hex_9f.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:20.363784+00:00
-- url     : https://prove2.me/theorems/9fd58f85-7e4a-4b6f-aa3d-2ef11e4caf1b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi lagrange sum 6d7fcf34a577: P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi lagrange sum 6d7fcf34a577
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi lagrange sum 6d7fcf34a577 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fubini Levi lagrange sum 6d7fcf34a577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CoordinateIdeals/FubiniLeviGen.lean#L13-L41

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577 (z w : J → ℂ) :
    ∑ p, ∑ q, Complex.normSq (z p * w q - z q * w p) =
      2 * (sqSum z * sqSum w - (reInner z w ^ 2 + reInner z (Complex.I • w) ^ 2)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FubiniLevi».«lagrange_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577
