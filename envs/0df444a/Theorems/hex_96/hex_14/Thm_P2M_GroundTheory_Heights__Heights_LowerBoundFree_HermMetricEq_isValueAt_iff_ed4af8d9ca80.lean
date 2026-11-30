-- Prove2me | Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:41.754128+00:00
-- url     : https://prove2.me/theorems/9614d718-2534-55ed-9f59-7efdb3e1058f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At iff ed4af8d9ca80: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At iff ed4af8d9ca80
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At iff ed4af8d9ca80 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At iff ed4af8d9ca80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L17-L23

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80 {s : Ω} {v : ℂ} :
    IsValueAt y s z v ↔ IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y s z v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«isValueAt_iff» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
