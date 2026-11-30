-- Prove2me | Theorems.hex_57.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:51:45.394869+00:00
-- url     : https://prove2.me/theorems/5721de1f-1629-5cc2-bdf5-165b54ec9649
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum piece a814724ba486: P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum pi
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum piece a814724ba486 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum piece a814724ba486 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L24-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L24-L69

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486 {D : Set (Fin e → ℂ)} (hD : MeasurableSet D) {Q : (Fin e → ℂ) → (Fin e → ℂ)}
    (hQd : ∀ u ∈ D, DifferentiableAt ℂ Q u)
    (hdet : ∀ u ∈ D, LinearMap.det (fderiv ℂ Q u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hinj : InjOn Q D) {h : (Fin e → ℂ) → ℝ} (hm : Measurable fun u : D => h u) :
    Measurable (fun y => ENNReal.ofReal (fibSum D Q h y)) ∧
      ∫⁻ y, ENNReal.ofReal (fibSum D Q h y) = ∫⁻ u in D, ENNReal.ofReal (h u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LintegralFibSum».«lintegral_fibSum_piece» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486
