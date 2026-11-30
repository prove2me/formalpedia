-- Prove2me | Theorems.hex_5d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:49.636145+00:00
-- url     : https://prove2.me/theorems/5db4d5b2-1c33-57bf-a477-ccb9c49937da
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq segre Coord ne zero 9705f2e401da: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq segre Coord ne zero 9705f2e401
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq segre Coord ne zero 9705f2e401da construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq segre Coord ne zero 9705f2e401da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L49-L56

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da (hz : z ∈ mcPts (mCoordIdeal y)) {c : (k : K) → ι k}
    (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) : segreCoord y c ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«segreCoord_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da
