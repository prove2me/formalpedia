-- Prove2me | Theorems.hex_8d.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:51:54.941295+00:00
-- url     : https://prove2.me/theorems/8de8de30-ed1e-464e-9d02-2d2e499b39a3
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum fib Sum nonneg 0b57bf0287d9: P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum fib Sum nonneg 0b57bf0287d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum fib Sum nonneg 0b57bf0287d9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum fib Sum nonneg 0b57bf0287d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L20-L22

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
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
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9 (D : Set (Fin e → ℂ)) (Q : (Fin e → ℂ) → (Fin e → ℂ)) {h : (Fin e → ℂ) → ℝ}
    (hh : ∀ u, 0 ≤ h u) (y : Fin e → ℂ) : 0 ≤ fibSum D Q h y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LintegralFibSum».«fibSum_nonneg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9
